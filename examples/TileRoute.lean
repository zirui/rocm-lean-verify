import RocmLeanVerify.TileEntry
import ObjectWords
import Source

open RocmLeanVerify TileEntry

def observed (i : Fin 128) := run vgprs objectWords i.val

def requiredRoute (i : Fin 128) : Route := ⟨16*(src i).val,16*i.val,16*(get i).val,16*i.val⟩

def main : IO UInt32 := do
  for i in List.finRange 128 do
    let some xs := observed i | IO.eprintln s!"unsupported: opcode, register or dependency lane={i}"; return 20
    let some r := route xs | IO.eprintln s!"unknown: no single published transfer lane={i}"; return 22
    if r != requiredRoute i then
      IO.eprintln s!"refuted: route lane={i} src={r.src} put={r.put} get={r.getByte} dst={r.dst}"
      return 21
  return 0
