#!/usr/bin/env bash
# Copy the working tree, without .git, into a scratch directory for a negative control.
# The workflow calls this instead of repeating the command in every control step:
# GitHub rejects a workflow file larger than 512,000 bytes.
set -euo pipefail
dest="$1"
mkdir -p "$dest"
find . -maxdepth 1 -mindepth 1 ! -name .git -exec cp -a --reflink=auto -t "$dest" {} +
