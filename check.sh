#!/usr/bin/env bash
# Fresh proof objects only. A failure never emits an authorized smoke header.
set -euo pipefail
[[ $# = 1 || $# = 2 || $# = 4 || ($# = 5 && $3 = --tile-entry) || ($# = 3 && ($3 = --exchange || $3 = --mfma || $3 = --plan-exchange || $3 = --plan-fragment)) ]] || {
    echo 'usage: bash check.sh NEW_DIRECTORY [CODE_OBJECT [--exchange | --mfma | ENTRY TRUSTED_SPEC.lean | --tile-entry ENTRY TRUSTED_ROUTE.lean] | JSON --plan-{exchange,fragment}]' >&2; exit 2; }
trap 'rc=$?; case $rc in 124) echo timeout >&2;; 20|21|22) :;; *) echo "tool failure (exit $rc)" >&2;; esac' ERR
root=$(cd -- "$(dirname -- "$0")" && pwd)
lean=$(realpath "${LEAN_BIN:?set LEAN_BIN to the official Linux x86_64 Lean 4.24.0 binary}")
umask 077
mkdir -- "$1"
out=$(cd -- "$1" && pwd)
cp "$root"/{RocmLeanVerify.lean,examples/{Plans,Checks,Audit,FP4Shuffle,TransposeHandoff,GemmBackedge,GemmMatrix,GemmSetup,GemmLaunch,GemmGuarded,GemmOutput,GemmFlow,GemmPackets,EmitPackets,GemmEndToEnd,RouterHoldout,GemmRounding,AdamFrame,AdamMath,AdamInput,AdamAccuracy}.lean,tests/captures/mi355x/{copy/CopyWords,handoff/HandoffWords,handoff/LaneWords,vmcnt/LoopWords,vmcnt/WarWords,vmcnt/ExitWords,vmcnt/TailWords,vmcnt/WarExitWords,vmcnt/PrologueWords,vmcnt/SafePrologue,vmcnt/StoreWords,vmcnt/ConvertWords,router/HoldoutWords}.lean,smoke/{Emit.lean,smoke.hip},lean-toolchain} "$out/"
mkdir "$out/RocmLeanVerify"
cp "$root"/RocmLeanVerify/*.lean "$out/RocmLeanVerify/"
extra=()
if [[ ${3:-} = --plan-exchange || ${3:-} = --plan-fragment ]]; then
    mode=plan; task=${3#--plan-}; diag=PlanProfile; cert=PlanResult; audits=(plan_checked)
    cp -- "$2" "$out/candidate.json"
    cp "$root/examples/"{import_plan.py,PlanProfile.lean,PlanResult.lean} "$out/"
    extra=(candidate.json import_plan.py)
elif [[ $# -ge 2 ]]; then
    cp -- "$2" "$out/kernel.co"
    audits=(object_checked object_result)
    entry=${3:-tile}; mode=transfer; diag=DiagnoseTransfer; cert=Transfer
    case ${3:-} in
      --tile-entry) mode=tile-entry; entry=$4; diag=TileRoute; cert=TileResult; audits+=(RocmLeanVerify.TileEntry.ordered); cp -- "$5" "$out/Source.lean";;
      --exchange) mode=exchange; entry=_Z8exchangePK6PacketPS_; diag=ExchangeProfile; cert=ExchangeResult; audits+=(table_pointers indexed_pointers decoded_handoff scratch_disjoint exchange_final);;
      --mfma) mode=mfma; entry=mfma; diag=MfmaProfile; cert=MfmaResult; audits+=(frame exact_integer);;
      *) cp -- "${4:-$root/examples/TileSpec.lean}" "$out/Source.lean";;
    esac
    cp "$root/examples/$diag.lean" "$root/examples/$cert.lean" "$root/smoke/import_elf.py" "$out/"
    extra=(kernel.co import_elf.py entry.txt)
    printf '%s\n' "$entry" > "$out/entry.txt"
fi
cd "$out"
unset LEAN_SYSROOT LEAN_SRC_PATH
export LEAN_PATH="$out" CUDA_VISIBLE_DEVICES='' HIP_VISIBLE_DEVICES='' ROCR_VISIBLE_DEVICES=''
sha256sum "$lean" | tee toolchain.sha256
echo "8fadc3ed92cc9decb94c96ee9c0876e91e03a3a5e69138f32114f02789e2766c  $lean" | sha256sum --check --status
"$lean" --version | tee version.txt
grep -Fq 'version 4.24.0, x86_64-unknown-linux-gnu, commit 797c613eb9b6d4ec95db23e3e00af9ac6657f24b,' version.txt
flags=(-j1 -M2048 -DwarningAsError=true)
# Each independent shape uses the same 120s / 2 GiB kernel gate. Both
# aggregate theorems still quantify over all four depths and every wave.
startup=()
for side in 256 272; do
    safe=false; block=0; if [[ $side = 272 ]]; then safe=true; block=1; fi
    for k in 384 512 640 1024; do
        part=Startup${side}K${k}; startup+=("$part")
        cat > "$part.lean" <<EOF
import GemmSetup
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem GemmLaunch.k${side}_${k} : ∀ w : Fin 4, GemmLaunch.startupCheck $safe $side $k $block $block w = some () := by
  intro w; have casesW : w=0 ∨ w=1 ∨ w=2 ∨ w=3 := by omega
  rcases casesW with h|h|h|h <;> subst w <;> decide +kernel
EOF
    done
done
modules=(RocmLeanVerify/Gfx950 RocmLeanVerify/Lds RocmLeanVerify/Descriptor RocmLeanVerify RocmLeanVerify/Packets RocmLeanVerify/Diagnostic Plans Checks RocmLeanVerify/Copy CopyWords FP4Shuffle RocmLeanVerify/Handoff RocmLeanVerify/Lane HandoffWords LaneWords TransposeHandoff RocmLeanVerify/VMWindow LoopWords WarWords ExitWords GemmBackedge HoldoutWords RouterHoldout RocmLeanVerify/Rounding ConvertWords GemmRounding RocmLeanVerify/WaveStore RocmLeanVerify/Fused RocmLeanVerify/GridDot RocmLeanVerify/Scalar RocmLeanVerify/Compare RocmLeanVerify/PackedOp RocmLeanVerify/MatrixI8 RocmLeanVerify/Ingress TailWords WarExitWords PrologueWords SafePrologue GemmMatrix GemmSetup "${startup[@]}" GemmLaunch GemmGuarded RocmLeanVerify/MatrixStore StoreWords GemmOutput RocmLeanVerify/Retirement GemmFlow RocmLeanVerify/Offset GemmPackets EmitPackets GemmEndToEnd RocmLeanVerify/Packed RocmLeanVerify/DivideBound RocmLeanVerify/Seeds AdamMath RocmLeanVerify/Dispatch AdamInput AdamFrame AdamAccuracy)
if [[ $# -ge 2 ]]; then
    if [[ $mode = plan ]]; then
        timeout 120 python3 import_plan.py candidate.json "$task" > PlanData.lean
        modules+=(PlanData)
    else
        timeout 120 python3 import_elf.py kernel.co "$entry" "$mode" > ObjectWords.lean
        if [[ $mode = transfer || $mode = tile-entry ]]; then modules+=(Source); fi
        if [[ $mode = tile-entry ]]; then modules+=(RocmLeanVerify/TileEntry); fi
        modules+=(ObjectWords)
    fi
    modules+=("$diag" "$cert")
    { echo "import $cert"; cat Audit.lean; printf '#print axioms %s\n' "${audits[@]}"; } > Audit.tmp
    mv Audit.tmp Audit.lean
fi
for module in "${modules[@]}"; do
    if [[ $module = "${cert:-}" ]]; then timeout 120 "$lean" "${flags[@]}" --run "$diag.lean"; fi
    case $module in GemmOutput) limit=720;; AdamInput) limit=300;; *) limit=120;; esac
    timeout "$limit" "$lean" "${flags[@]}" -o "$module.olean" "$module.lean" || {
        rc=$?
        if [[ $module = "${cert:-}" && $rc = 1 ]]; then echo 'unknown: certificate not established' >&2; exit 22; fi
        if [[ $rc = 124 ]]; then echo timeout >&2; else echo "tool failure: $module (exit $rc)" >&2; fi
        exit "$rc"
    }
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
# Executable whole-grid diagnostic; it does not introduce a native-decide axiom.
timeout 900 "$lean" "${flags[@]}" --run GemmFlow.lean > gemm-flow.log
sha256sum "${extra[@]}" RocmLeanVerify/* *.lean *.olean lean-toolchain smoke.hip plans.hpp axioms.log gemm-flow.log toolchain.sha256 version.txt > CPU.sha256
printf 'PASS: proof audit complete; see %s/CPU.sha256\n' "$out"
