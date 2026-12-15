#!/usr/bin/env bash
# Inventory all DS sites; optionally evaluate the reviewed Bytes16 performance profile.
set -euo pipefail
[[ $# == 1 || $# == 2 ]] || { echo 'usage: bash scan_lds.sh unbundled.hsaco [CPU_PROOF_DIR]' >&2; exit 2; }
"${OBJDUMP:-llvm-objdump}" -d "$1" | awk '
  /^[[:xdigit:]]+ <.*>:$/ {print; entries++; next}
  /^[[:space:]]+ds_/ {print; sites++}
  END {if (!entries) exit 1; printf "inventory: %d symbols, %d static DS sites\n", entries, sites}'
sha256sum -- "$1"
if [[ $# == 2 ]]; then
  here=$(dirname "$0")
  entry=_ZN12primus_turbo12_GLOBAL__N_119transpose_2d_kernelINS0_7Bytes16ELi16ELb0EEEvPKT_PS3_iil
  facts=$(python3 "$here/../smoke/import_elf.py" "$1" "$entry" primus-b128)
  read -r pc pitch <<< "$facts"
  LEAN_PATH="$(realpath "$2")" "${LEAN_BIN:?set LEAN_BIN}" --run "$here/LdsReport.lean" "$pc" "$pitch"
fi
