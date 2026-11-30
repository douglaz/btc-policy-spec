#!/usr/bin/env python3
"""Hold .github/workflows/gates.yml to its shard layout.

The build-formal job builds the formal layer once and publishes tools/formal/.lake
as an artifact. The gates job depends on build-formal and runs once per matrix
shard, and a step runs only on the shard its `if:` names. A step with no `if:`
would run on every shard; one naming a shard outside the matrix would run on none,
and a control that never runs proves nothing. So: build-formal builds the formal
layer and uploads it, gates needs build-formal, the shard list is 0..N-1, the
checkout, install-nix, and artifact download/restore steps are unconditional, the
full gate runs on shard 0 with its replay, and every other step names exactly one
shard.
"""

from pathlib import Path
import re
import sys

import yaml

ROOT = Path(__file__).resolve().parent.parent
BUILD_JOB = "build-formal"
ALL_GATES = "Run all gates"
ALL_GATES_BODY = "nix develop --command bash tools/check-all.sh"
FORMAL_SETUP = "Build the formal layer the controls copy"
FORMAL_SETUP_BODY = "nix develop --command bash tools/check_formal.sh --no-replay"
ARTIFACT_UPLOAD = "Upload the formal build artifact"
ARTIFACT_DOWNLOAD = "Download the formal build artifact"
ARTIFACT_RESTORE = "Restore the formal build artifact"
UNCONDITIONAL_USES = (
    "actions/checkout@",
    "cachix/install-nix-action@",
    "actions/download-artifact@",
)
UNCONDITIONAL_NAMES = (ARTIFACT_RESTORE,)


def main():
    workflow = yaml.safe_load((ROOT / ".github/workflows/gates.yml").read_text())
    jobs = workflow.get("jobs", {})
    errors = []

    build_job = jobs.get(BUILD_JOB)
    if not isinstance(build_job, dict):
        errors.append(f"job '{BUILD_JOB}' is missing")
    else:
        build_steps = build_job.get("steps", [])
        if not any(
            s.get("name") == FORMAL_SETUP and s.get("run", "").strip() == FORMAL_SETUP_BODY
            for s in build_steps
        ):
            errors.append(
                f"job '{BUILD_JOB}' does not run '{FORMAL_SETUP}' with '{FORMAL_SETUP_BODY}'"
            )
        if not any(
            s.get("name") == ARTIFACT_UPLOAD
            and s.get("uses", "").startswith("actions/upload-artifact@")
            for s in build_steps
        ):
            errors.append(f"job '{BUILD_JOB}' is missing '{ARTIFACT_UPLOAD}'")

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
    for step in job["steps"]:
        name = step.get("name") or step.get("uses") or "(unnamed)"
        uses = step.get("uses", "")
        cond = step.get("if")
        seen_names.add(name)
        if uses:
            seen_uses.append(uses)
        if uses.startswith(UNCONDITIONAL_USES) or name in UNCONDITIONAL_NAMES:
            if cond is not None:
                errors.append(f"step '{name}' has an if: and must run on every shard")
        elif name == ALL_GATES:
            if cond != "matrix.shard == 0":
                errors.append(f"step '{name}' has if: {cond!r}, not 'matrix.shard == 0'")
            if step.get("run", "").strip() != ALL_GATES_BODY:
                errors.append(f"step '{name}' does not run exactly '{ALL_GATES_BODY}'")
        else:
            m = re.fullmatch(r"matrix\.shard == (\d+)", cond) if isinstance(cond, str) else None
            if m is None or int(m.group(1)) not in shards:
                errors.append(
                    f"step '{name}' has if: {cond!r}, not 'matrix.shard == N' with N in the shard list"
                )

    for prefix in UNCONDITIONAL_USES:
        if not any(u.startswith(prefix) for u in seen_uses):
            errors.append(f"step '{prefix}...' is missing")
    for name in (ARTIFACT_DOWNLOAD, ARTIFACT_RESTORE, ALL_GATES):
        if name not in seen_names:
            errors.append(f"step '{name}' is missing")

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
