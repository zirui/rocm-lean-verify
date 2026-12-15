#!/usr/bin/env bash
# Inventory one native TU. Run from a fresh output directory per file.
set -eu -o pipefail
p=${PT:?set PT to the absolute Primus-Turbo checkout}; src=${1:?relative source path}
b=${LLVM_BIN:-/opt/rocm/llvm/bin}
hipcc -O2 -std=c++20 --offload-arch=gfx950 --genco -I"$p/csrc" -I"$p/csrc/include" \
    -I"$p/3rdparty/composable_kernel/include" -I"${HK_INCLUDE:-$p/3rdparty/hipkittens/include}" \
    -DPRIMUS_TURBO_GFX950 -DBUILD_CK_BACKEND -DCK_TILE_USE_OCP_FP8 -DKITTENS_CDNA4 -DDISABLE_ROCSHMEM "$p/$src" -o unit.bundle
"$b/clang-offload-bundler" --type=o --unbundle --targets=hipv4-amdgcn-amd-amdhsa--gfx950 --input=unit.bundle --output=unit.hsaco
readelf --dyn-syms --wide unit.hsaco | awk '$4=="OBJECT" && $8~/\.kd$/ {print $8}' > entries.txt
if [[ -s entries.txt ]]; then
    OBJDUMP="$b/llvm-objdump" bash "$(dirname "$0")/../examples/scan_lds.sh" unit.hsaco > inventory
fi
sha256sum unit.hsaco > digest
