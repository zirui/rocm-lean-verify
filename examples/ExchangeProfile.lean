import Checks
import RocmLeanVerify.Handoff
import RocmLeanVerify.Lane
import RocmLeanVerify.Diagnostic
import ObjectWords

open RocmLeanVerify Examples
namespace ExchangeISA

-- Reviewed gfx950 block summaries, in execution order. A PC-relative address
-- consists of GETPC, a signed low-word addition and ADDC with high word -1.
private def disp (nextWord column : Nat) := (2^32 + tableAddr + column - (entryPC + 4*nextWord)) % 2^32
private abbrev vm : Event Bool := .issue true
private abbrev lg : Event Bool := .issue false
private abbrev v0 : Event Bool := .waitZero true
private abbrev l0 : Event Bool := .waitZero false

def off (column : Nat) (i : Fin 128) := tableWords[3*i.val+column]! / 16 * 16

def columnBase (bias word pair : Nat) := Gfx950.scalarAddress (bias+entryPC+4*word)
  (fun _ => none) none pair ((objectWords.drop word).take 5)

-- Reaching definitions in this bound entry: the initial AND defines v4;
-- each MAD reads v4, an encoded stride and the scalar column base.
def tablePointer (code : List Nat) (i : Fin 128) (baseWord pair madWord outV : Nat) := do
  let a ← Gfx950.scalarAddress (entryPC+4*baseWord) (fun _ => none) none pair ((code.drop baseWord).take 5)
  let regs := fun r => if r == 256 then some (Lane.Value.num (.ofNat 32 i.val))
    else if r == pair then some (.num (.ofNat 32 a))
    else if r == pair+1 then some (.num (.ofNat 32 (a/2^32))) else none
  let regs ← Lane.eval regs (code.take 2 ++ (code.drop madWord).take 2)
  Lane.wide regs (256+outV)

-- The pre-window stage address is still supplied under the table contract.
def windowOps (i : Fin 128) := Handoff.replay (fun r => match r with
    | 0 => (tablePointer objectWords i 39 0 52 0).map (.ofNat 32)
    | 1 => (tablePointer objectWords i 39 0 52 0).map (fun a => .ofNat 32 (a / 2^32))
    | 3 => some (.ofNat 32 (off 1 i)) | _ => none)
  (fun _ => false) (fun a => if a < tableAddr || a % 4 != 0 then none
    else tableWords[(a-tableAddr)/4]?.map (.ofNat 32)) ((objectWords.drop 57).take 11)

private def before : List (List Nat × Event Bool) := [
  -- v4 = local x. Form &map[x][0] (stride 12); fetch its byte offset.
  ([0x260800ff,1023,0xbe841c00,0x8004ff04,disp 3 0,0x8205ff05,0xffffffff,
    0xd1e80402,0x00111904], .other), ([0xdc508000,0x017f0002],vm),
  ([0xc00a0101,0],lg), ([0xd1c80002,0x02291500],.other), ([0xc0060080,4],lg),
  -- Form &map[0][1]; extract z. Mask source to a packet boundary.
  ([0xbe801c00,0x8000ff00,disp 18 4,0x8201ff01,0xffffffff,0xd1c80003,0x02292900],.other),
  ([0xbf8c0f70],v0), ([0x260202d0],.other), ([0xbf8cc07f],l0), ([0xdc5c8000,0x06040001],vm),
  -- v2 = 16*((sizeY*sizeZ*x)+(sizeZ*y)+z) = 16*x for (128,1,1).
  -- Form &map[x][1] and &map[0][2]. Scratch slots are at 2048+v2.
  ([0xd1e80000,0x00011904,0x8f009002,0x92000300,0xd2850005,0x00020800,0xd1c30002,
    0x04140702,0xd1fe0002,0x02120702,0xbe801c00,0x8000ff00,disp 40 8,0x8201ff01,0xffffffff],.other),
  ([0xbf8c0f70],v0), ([0xd9be0800,0x00000602],lg), ([0xbf8c0f70],v0),
  ([0xdc508000,0x037f0000],vm), ([0xd9fe0800,0x06000002],lg),
  ([0xd1e80000,0x00011904],.other), ([0xbf8c0f70],v0), ([0x260606d0],.other), ([0xbf8cc07f],l0)]

private def handoffCode : List (List Nat) := [[0xd9be0000,0x00000603], [0xbf8cc07f],
  [0xbf8cc07f], [0xbf8a0000], [0xdc508000,0x007f0000], [0xbf8c0f70], [0x260000d0], [0xd9fe0000,0x06000000]]

private def afterWindow : List (List Nat × Event Bool) := [([0x24000884],.other), ([0xbf8cc07f],l0),
  ([0xd9be0800,0x00000602],lg), ([0xbf8cc07f],l0), ([0xd9fe0800,0x06000002],lg),
  ([0xbf8cc07f],l0), ([0xdc7c8000,0x00060600],vm), ([0xbf810000],.other)]

def blocks := before.map Prod.fst ++ handoffCode ++ afterWindow.map Prod.fst
def trace := before.map Prod.snd ++ Handoff.trace ((windowOps 0).getD []) ++ afterWindow.map Prod.snd

end ExchangeISA
open ExchangeISA

def main : IO UInt32 := do
  let status ← checkWords entryPC objectWords blocks.flatten
  if status != 0 then return status
  for i in List.finRange 128 do
    for (col, expected, pcOffset) in [(0,exchange.source i,108),(1,exchange.putAt i,228),(2,exchange.getAt i,264)] do
      if off col i != expected then
        IO.eprintln s!"refuted: exchange plan lane={i} pc={entryPC+pcOffset} expectedBytes={expected} actualBytes={off col i}"
        return 21
  return 0
