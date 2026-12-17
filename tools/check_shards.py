#!/usr/bin/env python3
"""Hold .github/workflows/gates.yml to its shard layout.

The build-formal job builds the formal layer once and publishes tools/formal/.lake
as an artifact. The gates job depends on build-formal and runs once per matrix
shard, and a step runs only on the shard its `if:` names. A step with no `if:`
would run on every shard; one naming a shard outside the matrix would run on none,
and a control that never runs proves nothing. So: build-formal unconditionally
builds, packs, and uploads the formal layer in order, gates needs build-formal,
the shard list is 0..N-1, the checkout, install-nix, and artifact download/restore
steps are unconditional and run before any gate step with matching artifact and
archive paths, the full gate runs on shard 0 with its replay, and every other step
names exactly one shard.
"""

from collections import Counter
from pathlib import Path
import re
import shlex
import sys

import yaml

from check_gate_controls import GROUPS

ROOT = Path(__file__).resolve().parent.parent
BUILD_JOB = "build-formal"
ALL_GATES = "Run all gates"
ALL_GATES_BODY = "nix develop --command bash tools/check-all.sh"
FORMAL_SETUP = "Build the formal layer the controls copy"
FORMAL_SETUP_BODY = "nix develop --command bash tools/check_formal.sh --no-replay"
ARTIFACT_PACK = "Pack the formal build artifact"
ARTIFACT_UPLOAD = "Upload the formal build artifact"
ARTIFACT_DOWNLOAD = "Download the formal build artifact"
DEV_SHELL = "Prepare development shell"
DEV_SHELL_BODY = "nix develop --command true"
ARTIFACT_RESTORE = "Restore the formal build artifact"
UNCONDITIONAL_USES = (
    "actions/checkout@",
    "cachix/install-nix-action@",
    "actions/download-artifact@",
)
UNCONDITIONAL_NAMES = (DEV_SHELL, ARTIFACT_RESTORE)
PYTHON_STEP = ["nix", "develop", "--command", "python3"]
PLANT_SHARDS = ("1/3", "2/3", "3/3")


def _extract_shell_paths(script: str, pattern: str) -> list[str]:
    matches = []
    for m in re.finditer(pattern, script):
        raw = m.group(1)
        matches.append(shlex.split(raw)[0] if raw else "")
    return matches


def main():
    workflow = yaml.safe_load((ROOT / ".github/workflows/gates.yml").read_text())
    jobs = workflow.get("jobs", {})
    errors = []

    upload_artifact_name = None
    upload_path = None
    upload_archive_file = None
    build_job = jobs.get(BUILD_JOB)
    if not isinstance(build_job, dict):
        errors.append(f"job '{BUILD_JOB}' is missing")
    else:
        build_steps = build_job.get("steps", [])
        setup_idx = pack_idx = upload_idx = None
        pack_run = ""
        for idx, s in enumerate(build_steps):
            sname = s.get("name")
            if sname == FORMAL_SETUP:
                setup_idx = idx
                if s.get("if") is not None:
                    errors.append(f"job '{BUILD_JOB}' step '{FORMAL_SETUP}' has an if: and must run unconditionally")
                if s.get("run", "").strip() != FORMAL_SETUP_BODY:
                    errors.append(f"job '{BUILD_JOB}' step '{FORMAL_SETUP}' does not run exactly '{FORMAL_SETUP_BODY}'")
            elif sname == ARTIFACT_PACK:
                pack_idx = idx
                pack_run = s.get("run", "")
                if s.get("if") is not None:
                    errors.append(f"job '{BUILD_JOB}' step '{ARTIFACT_PACK}' has an if: and must run unconditionally")
            elif sname == ARTIFACT_UPLOAD:
                upload_idx = idx
                if s.get("if") is not None:
                    errors.append(f"job '{BUILD_JOB}' step '{ARTIFACT_UPLOAD}' has an if: and must run unconditionally")
                if not s.get("uses", "").startswith("actions/upload-artifact@"):
                    errors.append(f"job '{BUILD_JOB}' step '{ARTIFACT_UPLOAD}' does not use actions/upload-artifact@")
                w = s.get("with") or {}
                upload_artifact_name = w.get("name")
                upload_path = (w.get("path") or "").strip()
                if not upload_artifact_name:
                    errors.append(f"job '{BUILD_JOB}' step '{ARTIFACT_UPLOAD}' is missing with.name")
                if not upload_path:
                    errors.append(f"job '{BUILD_JOB}' step '{ARTIFACT_UPLOAD}' is missing with.path")
                else:
                    upload_archive_file = Path(upload_path).name
        if setup_idx is None:
            errors.append(f"job '{BUILD_JOB}' is missing '{FORMAL_SETUP}'")
        if pack_idx is None:
            errors.append(f"job '{BUILD_JOB}' is missing '{ARTIFACT_PACK}'")
        if upload_idx is None:
            errors.append(f"job '{BUILD_JOB}' is missing '{ARTIFACT_UPLOAD}'")
        if setup_idx is not None and pack_idx is not None and not (setup_idx < pack_idx):
            errors.append(f"job '{BUILD_JOB}' must run '{FORMAL_SETUP}' before '{ARTIFACT_PACK}'")
        if pack_idx is not None and upload_idx is not None and not (pack_idx < upload_idx):
            errors.append(f"job '{BUILD_JOB}' must run '{ARTIFACT_PACK}' before '{ARTIFACT_UPLOAD}'")
        if upload_path:
            packed = _extract_shell_paths(pack_run, r'>\s*("[^"]+"|\'[^\']+\'|\S+)')
            if packed != [upload_path]:
                errors.append(
                    f"job '{BUILD_JOB}' step '{ARTIFACT_PACK}' writes {packed!r}, expected [{upload_path!r}]"
                )

    job = jobs["gates"]
    needs = job.get("needs")
    needs_list = [needs] if isinstance(needs, str) else list(needs or [])
    if BUILD_JOB not in needs_list:
        errors.append(f"job 'gates' does not list '{BUILD_JOB}' in needs:")

    shards = job.get("strategy", {}).get("matrix", {}).get("shard")
    if not isinstance(shards, list) or not shards or shards != list(range(len(shards))):
        print(f"FAIL: the matrix shard list is {shards!r}, not [0, 1, ..., N-1]")
        return 1

    seen_uses = []
    seen_names = set()
    controls = Counter()
    plant_shards = Counter()
    checked_layout = 0
    full_gate_idx = None
    dev_shell_idx = download_idx = restore_idx = first_gate_idx = None
    download_artifact_name = None
    download_path = ""
    restore_run = ""
    for idx, step in enumerate(job["steps"]):
        name = step.get("name") or step.get("uses") or "(unnamed)"
        uses = step.get("uses", "")
        cond = step.get("if")
        seen_names.add(name)
        if uses:
            seen_uses.append(uses)
        if name == ARTIFACT_DOWNLOAD:
            download_idx = idx
            w = step.get("with") or {}
            download_artifact_name = w.get("name")
            download_path = (w.get("path") or ".").strip().rstrip("/")
            if not download_artifact_name:
                errors.append(f"step '{ARTIFACT_DOWNLOAD}' is missing with.name")
        if name == DEV_SHELL:
            dev_shell_idx = idx
            if step.get("run", "").strip() != DEV_SHELL_BODY:
                errors.append(f"step '{DEV_SHELL}' does not run exactly '{DEV_SHELL_BODY}'")
        if name == ARTIFACT_RESTORE:
            restore_idx = idx
            restore_run = step.get("run", "")
        if uses.startswith(UNCONDITIONAL_USES) or name in UNCONDITIONAL_NAMES:
            if cond is not None:
                errors.append(f"step '{name}' has an if: and must run on every shard")
        elif name == ALL_GATES:
            full_gate_idx = idx
            if first_gate_idx is None:
                first_gate_idx = idx
            if cond != "matrix.shard == 0":
                errors.append(f"step '{name}' has if: {cond!r}, not 'matrix.shard == 0'")
            if step.get("run", "").strip() != ALL_GATES_BODY:
                errors.append(f"step '{name}' does not run exactly '{ALL_GATES_BODY}'")
        else:
            if first_gate_idx is None:
                first_gate_idx = idx
            m = re.fullmatch(r"matrix\.shard == (\d+)", cond) if isinstance(cond, str) else None
            if m is None or int(m.group(1)) not in shards:
                errors.append(
                    f"step '{name}' has if: {cond!r}, not 'matrix.shard == N' with N in the shard list"
                )
                continue
            if step.get("continue-on-error", False):
                errors.append(f"step '{name}' must fail the job when its control fails")
            command = step.get("run", "").split()
            if command[:4] != PYTHON_STEP:
                continue
            script, *args = command[4:] or [""]
            if script == "tools/check_gate_controls.py":
                controls.update(args or GROUPS.keys())
                if (not args or "quick" in args) and (
                    full_gate_idx is None or m.group(1) != "0"
                ):
                    errors.append("quick controls must run after the full gate on shard 0")
            elif script == "tools/control_quick.py" and not args:
                controls["quick"] += 1
                if full_gate_idx is None or m.group(1) != "0":
                    errors.append("quick controls must run after the full gate on shard 0")
            elif script == "tools/check_formal_controls.py" and args[:1] == ["--shard"] and len(args) == 2:
                plant_shards[args[1]] += 1
            elif script == "tools/check_shards.py" and not args:
                checked_layout += 1

    expected_controls = Counter(group for group in GROUPS if group != "plants" or not plant_shards)
    if controls != expected_controls:
        errors.append(f"control group inventory differs: missing {dict(expected_controls - controls)}, "
                      f"unexpected or repeated {dict(controls - expected_controls)}")
    if plant_shards and plant_shards != Counter(PLANT_SHARDS):
        errors.append(f"formal plant shard inventory differs: expected {list(PLANT_SHARDS)}, "
                      f"got {dict(plant_shards)}")
    if checked_layout != 1:
        errors.append(f"expected one shard layout check, found {checked_layout}")

    for prefix in UNCONDITIONAL_USES:
        if not any(u.startswith(prefix) for u in seen_uses):
            errors.append(f"step '{prefix}...' is missing")
    for name in (DEV_SHELL, ARTIFACT_DOWNLOAD, ARTIFACT_RESTORE, ALL_GATES):
        if name not in seen_names:
            errors.append(f"step '{name}' is missing")

    if upload_artifact_name and download_artifact_name and upload_artifact_name != download_artifact_name:
        errors.append(
            f"artifact name mismatch: '{ARTIFACT_UPLOAD}' uses {upload_artifact_name!r}, "
            f"'{ARTIFACT_DOWNLOAD}' uses {download_artifact_name!r}"
        )
    if upload_archive_file and restore_run:
        expected_restore = f"{download_path}/{upload_archive_file}"
        restored = _extract_shell_paths(restore_run, r'-xzf\s+("[^"]+"|\'[^\']+\'|\S+)')
        if restored != [expected_restore]:
            errors.append(
                f"step '{ARTIFACT_RESTORE}' reads {restored!r}, expected [{expected_restore!r}]"
            )
    if download_idx is not None and restore_idx is not None and not (download_idx < restore_idx):
        errors.append(f"step '{ARTIFACT_DOWNLOAD}' must run before '{ARTIFACT_RESTORE}'")
    if dev_shell_idx is not None and first_gate_idx is not None and not (dev_shell_idx < first_gate_idx):
        errors.append(f"step '{DEV_SHELL}' must run before every gate and control step")
    if restore_idx is not None and first_gate_idx is not None and not (restore_idx < first_gate_idx):
        errors.append(f"step '{ARTIFACT_RESTORE}' must run before every gate and control step")

    if "--no-replay" in (ROOT / "tools/check-all.sh").read_text():
        errors.append("tools/check-all.sh contains --no-replay: the full gate always replays")

    for e in errors:
        print(f"FAIL: {e}")
    if errors:
        return 1
    print(f"shards: every step of gates.yml runs on exactly the shards it should, over {len(shards)} shards")
    return 0


if __name__ == "__main__":
    sys.exit(main())
