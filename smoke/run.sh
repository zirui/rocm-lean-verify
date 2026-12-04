#!/usr/bin/env bash
# Run only on an already authorized, isolated MI355X. Never consumes a prebuilt proof or plan.
set -euo pipefail
root=$(cd -- "$(dirname -- "$0")/.." && pwd)
[[ $# = 1 ]] || { echo 'usage: bash smoke/run.sh NEW_DIRECTORY' >&2; exit 2; }
bash "$root/check.sh" "$1"
cd "$1"
sha256sum --check --status CPU.sha256
hipcc=$(command -v "${HIPCC:-hipcc}")
"$hipcc" --version | tee hipcc-version.txt
"$hipcc" -O2 -std=c++17 --offload-arch=gfx950 -x hip smoke.hip -o smoke
sha256sum "$hipcc" > compiler.sha256
./smoke | tee observations.log
sha256sum CPU.sha256 smoke hipcc-version.txt compiler.sha256 observations.log > GPU.sha256.tmp
mv GPU.sha256.tmp GPU.sha256
