#!/usr/bin/env bash
# Build isolated copies of two tensor bindings, without substituting an older wheel's _C.
# Run in a fresh scratch directory inside a ROCm PyTorch development environment.
set -eu
p=${PT:?absolute Primus-Turbo checkout}
t=$(python -c 'import pathlib,torch; print(pathlib.Path(torch.__file__).parent)')
flags=(-DUSE_ROCM=1 -std=c++20 -O2 --offload-arch=gfx950 -fPIC -I"$p/csrc/include" -I"$t/include")
libs=(-L"$t/lib" -ltorch_hip -ltorch_cpu -lc10_hip -lc10)
case ${1:-} in
 offsets)
    sed 's|#include "pytorch/extensions.h"|#include <ATen/ATen.h>\n#include <c10/hip/HIPStream.h>\n#include <torch/library.h>|;s/at::cuda::getCurrentCUDAStream/c10::hip::getCurrentHIPStream/' \
        "$p/csrc/pytorch/grouped_gemm/utils/grouped_gemm_utils.cpp" > offsets.cpp
    echo 'TORCH_LIBRARY(rlv_offsets,m){m.def("compute(Tensor x) -> Tensor", &primus_turbo::pytorch::grouped_gemm_compute_offs);}' >> offsets.cpp
    hipcc "${flags[@]}" -shared offsets.cpp "$p/csrc/kernels/grouped_gemm/compute_group_offs.cu" "${libs[@]}" -o offsets.so;;
 attention)
    sed '/^void hk_attn_fwd_d128(/,$d; /#ifdef BUILD_HIPKITTENS_BACKEND/d; s|#include "../extensions.h"|#include <ATen/ATen.h>\n#include <torch/library.h>\n#include <c10/hip/HIPStream.h>|' \
        "$p/csrc/pytorch/attention/hk_attn.cpp" > hkbind.cpp
    printf '%s\n' '}' 'hipStream_t rlv_stream(){return c10::hip::getCurrentHIPStream();}' \
      'TORCH_LIBRARY(rlv_hk,m){m.def("fwd(Tensor q,Tensor k,Tensor v,Tensor(a!) o,Tensor(b!) lse,int sq,int sk,int b,int hq,int hkv,int w,float scale)->()", &primus_turbo::pytorch::hk_attn_fwd_d64);}' >> hkbind.cpp
    hipcc "${flags[@]}" -c hkbind.cpp -o hkbind.o
    original="$p/csrc/kernels/attention/hipkittens/hk_attn_fwd_d64_gfx950.cu"
    sed '1i#include <hip/hip_runtime.h>\nhipStream_t rlv_stream();' "$original" | sed 's/dim3(NUM_THREADS), smem_bytes>>>/dim3(NUM_THREADS), smem_bytes, rlv_stream()>>>/' > control.cu
    for var in original control; do
        src=$original; if [[ $var == control ]]; then src=control.cu; fi
        hipcc "${flags[@]}" -DKITTENS_CDNA4 -I"${HK_INCLUDE:-$p/3rdparty/hipkittens/include}" -c "$src" -o "hk-$var.o"
        hipcc --offload-arch=gfx950 -shared hkbind.o "hk-$var.o" "${libs[@]}" -o "hk-$var.so"
    done;;
 *) echo 'usage: bash corpus_bindings.sh {offsets|attention}' >&2; exit 2;;
esac
