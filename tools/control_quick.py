#!/usr/bin/env python3
"""Run the quick gate against a clean copy and isolated negative controls."""

from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
from quick_cache import CACHE, ROOT, git, worktree_state


def run_control(root, label, code, *expected):
    result = subprocess.run(["bash", "tools/check-all.sh", "--quick"], cwd=root,
                            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    lines = [line.strip() for line in result.stdout.splitlines()]
    summary_failures = [line for line in lines if line.startswith("FAIL  ")]
    matched = all(any(line.startswith(prefix) for line in lines) for prefix in expected)
    if code == 3:
        matched = lines == list(expected)
    if code == 1:
        matched = matched and len(summary_failures) == 1
    if result.returncode != code or not matched:
        raise ValueError(f"{label}: expected exit {code} and {expected!r}, "
                         f"got exit {result.returncode}\n{result.stdout}")
    for prefix in expected:
        line = next(line for line in lines if line.startswith(prefix))
        print(f"PASS {label} (quick exit {result.returncode}): {line}", flush=True)


def add_lean_input(root):
    with (root / "tools/formal/QuickControl.lean").open("xb") as stream:
        stream.write(b"-- A new input to the formal gate.\n")


def relax_formal_gate(root):
    with (root / "tools/check_formal.sh").open("ab") as stream:
        stream.write(b"exit 0\n")


def alter_output(path):
    with path.open("ab") as stream:
        stream.write(b"\n")


def change_figure(root):
    chapter = root / "02-onchain-contract.md"
    text = chapter.read_text(encoding="utf-8")
    old = "MUST be `older(4224679)`"
    if text.count(old) != 1:
        raise ValueError(f"expected one timelock control anchor in {chapter.name}")
    chapter.write_text(text.replace(old, "MUST be `older(4224680)`"), encoding="utf-8")


def main():
    key, _ = worktree_state(ROOT)
    entry = CACHE / key
    source = ROOT / entry
    if source.resolve() != source or not source.is_dir():
        raise ValueError(f"no cache for the current formal inputs at {entry}; run the full gate first")

    refusal = "formal inputs changed or no cached formal outputs: run the full gate"
    with tempfile.TemporaryDirectory(prefix="quick-controls-") as directory:
        pristine = Path(directory) / "pristine"
        subprocess.run(["git", "clone", "--quiet", "--no-checkout", "--no-hardlinks",
                        "--", ROOT, pristine], check=True)
        git(pristine, "read-tree", "HEAD")
        shutil.copytree(ROOT, pristine, dirs_exist_ok=True, symlinks=True,
                        ignore=shutil.ignore_patterns(".git", ".lake", ".beads", ".context",
                                                      ".gstack", "__pycache__"))
        shutil.copytree(source, pristine / entry, symlinks=True)
        clean = shutil.copytree(pristine, Path(directory) / "clean")
        run_control(clean, "clean cache", 0, "All gates passed.")

        formal = shutil.copytree(pristine, Path(directory) / "formal")
        add_lean_input(formal)
        run_control(formal, "untracked formal input", 3, refusal)

        relaxed = shutil.copytree(pristine, Path(directory) / "relaxed")
        relax_formal_gate(relaxed)
        run_control(relaxed, "changed formal gate", 3, refusal)

        missing = shutil.copytree(pristine, Path(directory) / "missing")
        shutil.rmtree(missing / entry)
        run_control(missing, "missing cache", 3, refusal)

        mismatch = shutil.copytree(pristine, Path(directory) / "mismatch")
        alter_output(mismatch / entry / "values.jsonl")
        run_control(mismatch, "mismatched cache", 3, refusal)

        chapter = shutil.copytree(pristine, Path(directory) / "chapter")
        change_figure(chapter)
        run_control(chapter, "wrong chapter figure", 1, "FAIL  copies",
                    "CHN-4 publishes 4224680 where S25.Figures.defaultNSequence emits 4224679")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(f"FAIL: {error}")
