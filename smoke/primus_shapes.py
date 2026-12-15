"""Generate MXFP6 CPU references or replay original gfx950 ELFs (usage: SCAN.md)."""
import ctypes as C
import os
import statistics
import sys

import numpy as np

shapes = [(32,32), (64,128), (96,160), (288,288)]
if sys.argv[1] == 'reference':
    import runpy
    import torch
    ref = runpy.run_path(sys.argv[2])['quantize_mxfp6_ref']
    torch.set_num_threads(2)
    torch.manual_seed(31)
    for m,n in shapes:
        x = torch.randn(m,n,dtype=torch.bfloat16)
        np.savez(f'ref-{m}-{n}.npz', x.view(torch.uint16).numpy(), *ref(x), *ref(x.T))
    sys.exit(0)

hip = C.CDLL('libamdhip64.so')
ptr = C.c_void_p

def check(status):
    if status: raise RuntimeError(f'HIP error {status}')


def upload(a):
    p = ptr()
    check(hip.hipMalloc(C.byref(p), C.c_size_t(a.nbytes)))
    check(hip.hipMemcpy(p, ptr(a.ctypes.data), C.c_size_t(a.nbytes), 1))
    return p


def download(a, p):
    check(hip.hipMemcpy(ptr(a.ctypes.data), p, C.c_size_t(a.nbytes), 2))


def kernel(path, symbol):
    module, fn = ptr(), ptr()
    check(hip.hipModuleLoad(C.byref(module), os.fsencode(path)))
    check(hip.hipModuleGetFunction(C.byref(fn), module, symbol.encode()))
    def launch(grid, args):
        params = (ptr * len(args))(*(C.addressof(a) for a in args))
        check(hip.hipModuleLaunchKernel(fn, *grid, 256, 1, 1, 0, ptr(), params, None))
    return launch


mode, bdf, *files = sys.argv[1:]
bus, count = C.create_string_buffer(32), C.c_int()
check(hip.hipGetDeviceCount(C.byref(count)))
check(hip.hipDeviceGetPCIBusId(bus,len(bus),0))
name = C.create_string_buffer(256)
check(hip.hipDeviceGetName(name,len(name),0))
if count.value != 1 or bus.value.decode().lower() != bdf.lower() or b'MI355X' not in name.value:
    raise SystemExit('expected one isolated MI355X at the selected BDF')
if mode == 'quant':
    fn = kernel(files[0], '_ZN12primus_turbo12_GLOBAL__N_121quantize_mxfp6_kernelI12hip_bfloat16Lb1ELb1ELi128ELNS_13MXFP6PrologueE0ELb0EEEvPKT_S6_S6_PhS7_S7_S7_Pfiiii')
    for m,n in shapes:
        with np.load(f'ref-{m}-{n}.npz') as data: x,*refs = data.values()
        out = [np.full_like(r,0xa5) for r in refs]
        gpu, *buffers = map(upload, [x,*out])
        nk, mk = (n+127)//128, (m+127)//128
        fn((2*((n+255)//256),4*((m+255)//256),1),
           [gpu,ptr(),ptr(),*buffers,ptr(),*map(C.c_int,(m,n,nk+2,mk+2))])
        for p,a,r,tiles,width in zip(buffers,out,refs,[nk,nk,mk,mk],[24576,1024]*2):
            download(a,p)
            view = (-1,tiles+2,width)  # skip guard K tiles, not valid in-tile padding
            assert np.array_equal(a.reshape(view)[:,:tiles],r.reshape(view)[:,:tiles]), (m,n,width)
        for p in [gpu,*buffers]: check(hip.hipFree(p))
        print('PASS packed row/col data and scale',m,n,flush=True)
elif mode in ('time','counters'):
    symbol = '_ZN12primus_turbo12_GLOBAL__N_119transpose_2d_kernelINS0_7Bytes16ELi16ELb0EEEvPKT_PS3_iil'
    variants = [kernel(path,symbol) for path in files]
    for m,n in [(1024,4096),(4096,4096)]:
        x = np.arange(m*n*4,dtype=np.int32).reshape(m,n,4)
        y = np.full((n,m,4),-1,dtype=x.dtype)
        a,b = upload(x),upload(y)
        args,grid = [a,b,C.c_int(m),C.c_int(n),C.c_int64(1)],(n//16,m//16,1)
        times = [[] for _ in variants]
        for fn in variants:
            check(hip.hipMemset(b,255,C.c_size_t(y.nbytes))); fn(grid,args); download(y,b)
            assert np.array_equal(y,x.transpose(1,0,2))
        if mode == 'time':
            start,end,ms = ptr(),ptr(),C.c_float()
            for event in (start,end): check(hip.hipEventCreate(C.byref(event)))
            for trial in range(12):
                for i in (range(len(variants)) if trial%2 == 0 else reversed(range(len(variants)))):
                    check(hip.hipEventRecord(start,ptr()))
                    for _ in range(20): variants[i](grid,args)
                    check(hip.hipEventRecord(end,ptr())); check(hip.hipEventSynchronize(end))
                    check(hip.hipEventElapsedTime(C.byref(ms),start,end))
                    if trial >= 2: times[i].append(ms.value*1000/20)
            for event in (start,end): check(hip.hipEventDestroy(event))
        for path,ts in zip(files,times):
            print('PASS transpose',m,n,path,'us',ts,'median',statistics.median(ts) if ts else '-',flush=True)
        check(hip.hipFree(a)); check(hip.hipFree(b))
else:
    raise ValueError(mode)
