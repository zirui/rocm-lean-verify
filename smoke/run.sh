#!/usr/bin/env bash
# Run only on an already authorized, isolated MI355X. Never consumes a prebuilt proof or plan.
set -euo pipefail
root=$(cd -- "$(dirname -- "$0")/.." && pwd)
[[ $# = 1 || $# = 2 || ($# = 5 && $3 = --tile-entry) || ($# = 3 && ($3 = --exchange || $3 = --mfma)) ]] || { echo 'usage: bash smoke/run.sh NEW_DIRECTORY [CODE_OBJECT [--exchange | --mfma | --tile-entry ENTRY TRUSTED_ROUTE.lean]]' >&2; exit 2; }
bash "$root/check.sh" "$@"
cd "$1"
sha256sum --check --status CPU.sha256
hipcc=$(command -v "${HIPCC:-hipcc}")
"$hipcc" --version | tee hipcc-version.txt
"$hipcc" -O2 -std=c++17 --offload-arch=gfx950 -x hip smoke.hip -o smoke
sha256sum "$hipcc" > compiler.sha256
args=()
if [[ $# -ge 2 ]]; then args+=(kernel.co "$(<entry.txt)"); fi
./smoke "${args[@]}" | tee observations.log
sha256sum CPU.sha256 smoke hipcc-version.txt compiler.sha256 observations.log > GPU.sha256.tmp
mv GPU.sha256.tmp GPU.sha256
