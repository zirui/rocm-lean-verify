#!/usr/bin/env bash
# Fresh proof objects only. A failure never emits an authorized smoke header.
set -euo pipefail
[[ $# = 1 ]] || { echo 'usage: bash check.sh NEW_DIRECTORY' >&2; exit 2; }
root=$(cd -- "$(dirname -- "$0")" && pwd)
lean=$(realpath "${LEAN_BIN:?set LEAN_BIN to the official Linux x86_64 Lean 4.24.0 binary}")
umask 077
mkdir -- "$1"
out=$(cd -- "$1" && pwd)
cp "$root"/{RocmLeanVerify.lean,examples/{Plans,Checks,Audit}.lean,smoke/{Emit.lean,smoke.hip},lean-toolchain} "$out/"
cd "$out"
unset LEAN_SYSROOT LEAN_SRC_PATH
export LEAN_PATH="$out" CUDA_VISIBLE_DEVICES='' HIP_VISIBLE_DEVICES='' ROCR_VISIBLE_DEVICES=''
sha256sum "$lean" | tee toolchain.sha256
echo "8fadc3ed92cc9decb94c96ee9c0876e91e03a3a5e69138f32114f02789e2766c  $lean" | sha256sum --check --status
"$lean" --version | tee version.txt
grep -Fq 'version 4.24.0, x86_64-unknown-linux-gnu, commit 797c613eb9b6d4ec95db23e3e00af9ac6657f24b,' version.txt
flags=(-j1 -M2048 -DwarningAsError=true)
for module in RocmLeanVerify Plans Checks; do
    timeout 120 "$lean" "${flags[@]}" -o "$module.olean" "$module.lean"
done
# Audit the fixed release obligations independently of how (or whether) a source declares them.
timeout 120 "$lean" "${flags[@]}" Audit.lean | tee axioms.log
awk 'NR==FNR {if ($1=="#print") {if (++want[$3]!=1) exit 1}; next}
    {name=$1; gsub(/\047/,"",name); if (want[name]!=1 || ++seen[name]!=1) exit 1;
     sub(/^[^ ]+ /, ""); if ($0!="does not depend on any axioms" &&
     $0 !~ /^depends on axioms: \[(propext|Quot\.sound)(, (propext|Quot\.sound))?\]$/) exit 1}
    END {for (n in want) if (!seen[n]) exit 1}' Audit.lean axioms.log
timeout 120 "$lean" "${flags[@]}" --run Emit.lean > plans.hpp.tmp
mv plans.hpp.tmp plans.hpp
sha256sum *.lean *.olean lean-toolchain smoke.hip plans.hpp axioms.log toolchain.sha256 version.txt > CPU.sha256
printf 'PASS: both plan bindings and rejection proofs checked; generated %s/plans.hpp\n' "$out"
