#!/usr/bin/env python3
"""Fingerprint the formal inputs and save or restore the formal gate's outputs."""

import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent
INPUTS = ("tools/formal", "tools/check_formal.sh", "flake.nix", "flake.lock")
LAKE = Path("tools/formal/.lake")
CACHE = LAKE / "quick-cache"
OUTPUTS = ("index.jsonl", "declarations.txt", "regions.jsonl", "values.jsonl")
UNAVAILABLE = 3
REFUSAL = "formal inputs changed or no cached formal outputs: run the full gate"


def git(root, *args):
    return subprocess.check_output(
        ["git", "--no-replace-objects", *args], cwd=root, stderr=subprocess.PIPE
    )


def input_path(name):
    return name != b"tools/formal/.lake" and not name.startswith(b"tools/formal/.lake/")


def fingerprint(entries):
    digest = hashlib.sha256()
    for name, blob in sorted(entries):
        digest.update(name + b"\0" + blob + b"\0")
    return digest.hexdigest()


def file_version(info):
    return info.st_dev, info.st_ino, info.st_mode, info.st_size, info.st_mtime_ns, info.st_ctime_ns


def regular_bytes(path):
    if path.resolve(strict=True) != path or not path.is_file():
        raise ValueError(f"expected a regular file at {path}")
    return path.read_bytes()


def worktree_state(root):
    object_format = git(root, "rev-parse", "--show-object-format").strip().decode("ascii")
    names = set(git(root, "ls-files", "-z", "--cached", "--others", "--exclude-standard",
                    "--", *INPUTS).split(b"\0")[:-1])
    names.update(os.fsencode(name) for name in INPUTS[1:])
    entries = []
    versions = hashlib.sha256()
    for name in sorted(filter(input_path, names)):
        path = root / os.fsdecode(name)
        try:
            before = file_version(path.lstat())
        except FileNotFoundError:
            continue
        contents = regular_bytes(path)
        if before != file_version(path.lstat()):
            raise ValueError(f"formal input changed while reading {path}")
        blob = hashlib.new(object_format)
        blob.update(f"blob {len(contents)}\0".encode("ascii"))
        blob.update(contents)
        entries.append((name, blob.hexdigest().encode("ascii")))
        versions.update(name + b"\0" + repr(before).encode("ascii") + b"\0")
    # File versions are local to this run and also catch edits reverted during the gate.
    return fingerprint(entries), versions.hexdigest()


def tree_fingerprint(root, commit):
    entries = []
    listing = git(root, "ls-tree", "-rz", "--full-tree", commit, "--", *INPUTS)
    for record in listing.split(b"\0")[:-1]:
        header, name = record.split(b"\t", 1)
        if input_path(name):
            mode, _, blob = header.split()
            if mode not in (b"100644", b"100755"):
                raise ValueError(f"expected a regular formal input at {os.fsdecode(name)}")
            entries.append((name, blob))
    return fingerprint(entries)


def manifest(key, contents):
    return {
        "input": key,
        "sha256": {name: hashlib.sha256(data).hexdigest() for name, data in contents.items()},
    }


def cached_outputs(entry, key):
    record = json.loads(regular_bytes(entry / "manifest.json"))
    contents = {name: regular_bytes(entry / name) for name in OUTPUTS}
    if record != manifest(key, contents):
        raise ValueError("cached output digests do not match")
    return contents


def restore(root, base):
    try:
        commit = git(root, "rev-parse", "--verify", "--quiet", "--end-of-options",
                     f"{base}^{{commit}}").strip().decode("ascii")
    except subprocess.CalledProcessError:
        print(f"check-all.sh: invalid base commit {base!r}", file=sys.stderr)
        return 2

    try:
        key, _ = worktree_state(root)
        if key != tree_fingerprint(root, "HEAD") or (
            base != "HEAD" and key != tree_fingerprint(root, commit)
        ):
            raise ValueError("formal inputs differ from a comparison commit")
        contents = cached_outputs(root / CACHE / key, key)
    except (OSError, ValueError, subprocess.CalledProcessError):
        print(REFUSAL, file=sys.stderr)
        return UNAVAILABLE

    with tempfile.TemporaryDirectory(dir=root / LAKE) as directory:
        temp = Path(directory)
        for name, data in contents.items():
            (temp / name).write_bytes(data)
        for name in contents:
            (temp / name).replace(root / LAKE / name)
    return 0


def store(root, initial_state):
    key, _ = initial_state
    lake = root / LAKE
    cache = root / CACHE
    if cache.resolve() != cache:
        raise ValueError("formal cache must be within the checkout")
    contents = {name: regular_bytes(lake / name) for name in OUTPUTS}
    cache.mkdir(exist_ok=True)

    entry = cache / key
    try:
        unchanged = contents == cached_outputs(entry, key)
    except (OSError, ValueError):
        unchanged = False

    # check-all.sh holds the folder lock through the hash check and publication.
    with tempfile.TemporaryDirectory(dir=cache) as directory:
        temp = Path(directory)
        staged = temp / "entry"
        if not unchanged:
            staged.mkdir()
            for name, data in contents.items():
                (staged / name).write_bytes(data)
            (staged / "manifest.json").write_text(json.dumps(manifest(key, contents)) + "\n",
                                                 encoding="utf-8")

        if worktree_state(root) != initial_state:
            raise ValueError("formal inputs changed during the run; cache entry was not written")
        if not unchanged:
            if entry.is_dir() and not entry.is_symlink():
                shutil.rmtree(entry)
            else:
                entry.unlink(missing_ok=True)
            staged.replace(entry)
    print(f"Formal outputs cached at {CACHE / key}")


def main(args):
    match args:
        case ["inputs"]:
            print(" ".join(worktree_state(ROOT)))
        case ["store", state]:
            store(ROOT, tuple(state.split()))
        case ["restore", base]:
            return restore(ROOT, base)
        case _:
            raise ValueError("unexpected formal cache arguments")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv[1:]))
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        print(f"check-all.sh: formal cache: {error}", file=sys.stderr)
        sys.exit(2)
