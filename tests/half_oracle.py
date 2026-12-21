"""IEEE binary16/binary32 bit-pattern oracle, using Python's struct module."""
import math
import struct

def bits(x):
    return int.from_bytes(struct.pack('<f',x),'little')

def half(n):
    return struct.unpack('<e',n.to_bytes(2,'little'))[0]

# Inputs divisible by neither lane index nor high-half tag; cover all half words.
for n in range(65536):
    x=half(n)
    print('w',n,'-' if math.isnan(x) else bits(x),sep='\t')
# Midpoints and both sides, including subnormal, binade and overflow boundaries.
for n in range(0x7c00):
    mid = (half(n)+half(n+1))/2 if n<0x7bff else 65520.0
    for sign in (0,1):
        for delta in (-1,0,1):
            word = (sign<<31) | (bits(mid)+delta)
            val=struct.unpack('<f',word.to_bytes(4,'little'))[0]
            try: result=int.from_bytes(struct.pack('<e',val),'little')
            except OverflowError: result=(sign<<15)|0x7c00
            print('n',word,result,sep='\t')
