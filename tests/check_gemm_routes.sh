#!/usr/bin/env bash
# Layer two: kernel-check the four decoded streams and the chained states of
# every block. The stage-one release and the generated sources stay separate.
set -euo pipefail
cpu=$(realpath "$1"); mkdir "$2"; out=$(realpath "$2"); jobs=${3:-1}
[[ $jobs =~ ^[1-4]$ ]]; lean=$(realpath "${LEAN_BIN:?set LEAN_BIN}")
(cd "$cpu" && sha256sum --check --status CPU.sha256)
echo "8fadc3ed92cc9decb94c96ee9c0876e91e03a3a5e69138f32114f02789e2766c  $lean" | sha256sum --check --status
tools=$(realpath "$(dirname "$0")"); splitter="$tools/packet_stages.py"
export LEAN_PATH="$out:$cpu" lean out splitter ROCR_VISIBLE_DEVICES='' HIP_VISIBLE_DEVICES='' CUDA_VISIBLE_DEVICES=''
check_one() {
    set -euo pipefail; cd "$out"; local m=$1 k=$2 x=$3 y=$4 id="Route${1}_${2}_${3}_${4}"
    local flags=(-s131072 -j1 -M2048 -DwarningAsError=true)
    printf 'import EmitPackets\n#eval EmitPackets.emit %d %d %d %d\n' "$m" "$k" "$x" "$y" > "Gen$id.lean"
    timeout 90 "$lean" "${flags[@]}" "Gen$id.lean" > "$id.lean"
    python3 "$splitter" "$id.lean" > "$id.modules"
    ulimit -s 262144; ulimit -v 25165824
    while read -r module; do
        timeout 900 "$lean" "${flags[@]}" -o "$module.olean" "$module.lean" > "$module.log" 2>&1 || { echo "FAIL $module" >&2; return 1; }
    done < "$id.modules"
    printf 'import %s\n#print axioms %s.valid\n' "$id" "$id" > "Audit$id.lean"
    timeout 120 "$lean" "${flags[@]}" "Audit$id.lean" > "$id.audit"
    grep -Exq "'${id}\.valid' (does not depend on any axioms|depends on axioms: \[(propext|Quot\.sound)(, (propext|Quot\.sound))?\])" "$id.audit"
    echo "PASS $id"
}
export -f check_one
# Check the longest dependency chain first, before spending time on smaller shapes.
for k in 1024 640 512 384; do
    echo "256 $k 0 0"
    for x in 0 1; do for y in 0 1; do echo "272 $k $x $y"; done; done
done | xargs -n4 -P "$jobs" bash -Eec 'trap "exit 255" ERR; check_one "$@"' _
cd "$out"; cases=(Route*.audit); [[ ${#cases[@]} = 20 ]]
# Recheck the public result statement against the certified streams, so the
# family theorem (not merely the data-validation claims) is the final gate.
cp "$tools/../examples/GemmEndToEnd.lean" .
flags=(-j1 -M2048 -DwarningAsError=true)
timeout 120 "$lean" "${flags[@]}" -o GemmEndToEnd.olean GemmEndToEnd.lean
python3 "$tools/gemm_family.py" > GemmFamily.lean
timeout 600 "$lean" "${flags[@]}" -o GemmFamily.olean GemmFamily.lean
printf '%s\n' 'import GemmFamily' '#print axioms Gfx950Gemm.checked' '#print axioms GemmEndToEnd.covers' '#print axioms GemmEndToEnd.frame' > AuditFamily.lean
timeout 600 "$lean" "${flags[@]}" AuditFamily.lean > Family.audit
[[ $(wc -l < Family.audit) -eq 3 ]]
for claim in Gfx950Gemm.checked GemmEndToEnd.covers GemmEndToEnd.frame; do
    grep -F "'$claim' " Family.audit | grep -Eq " depends on axioms: \[(propext|Quot\.sound)(, (propext|Quot\.sound))?\]$"
done
sha256sum "$cpu/CPU.sha256" "$tools"/{check_gemm_routes.sh,packet_stages.py,gemm_family.py} *.lean *.olean *.audit > Routes.sha256
echo "PASS: 20 kernel-checked dispatch certificates and Gfx950Gemm.checked; $out/Routes.sha256"
