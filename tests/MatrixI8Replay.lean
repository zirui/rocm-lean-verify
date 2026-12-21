import AccWords
import RocmLeanVerify.Memory
import RocmLeanVerify.Ingress

namespace MatrixI8Replay
open RocmLeanVerify Ingress

private def a (r k trial : Nat) : Int := if trial==0 || k+1==trial then ((91*r+57*k+13*r*k+7)%256 : Nat)- (128:Int) else 0
private def b (k n : Nat) : Int := ((103*n+29*k+9*k*n+113)%256 : Nat)-(128:Int)
private def c (r n : Nat) : Int := 997*(r:Int)-533*n-211
private def packed (f : Nat → Int) (offset : Nat) :=
  (List.range 4).foldl (fun word j => word ||| ((BitVec.ofInt 8 (f (offset+j))).toNat <<< (8*j))) 0

-- Pack a logical i8 matrix into the caller's lane fragments. Unlike the
-- numerical oracle, this round trip quantifies over *every* raw byte array.
private def fragment (depth base : Nat) (m : Nat → Nat → UInt8) : MatrixI8.Bank := fun reg lane => do
  guard (base≤reg && reg<base+depth/16 && lane<64)
  let j := (depth/4)*(lane/16)+4*(reg-base)
  return (Memory.assemble (m (lane%16) j) (m (lane%16) (j+1)) (m (lane%16) (j+2)) (m (lane%16) (j+3))).toNat

theorem layout (m : Nat → Nat → UInt8) (shape : depth=32 ∨ depth=64) (axis : Fin 16) (k : Fin depth) (base : Nat) :
    MatrixI8.element (fragment depth base m) base depth axis.val k.val = some (m axis.val k.val).toBitVec.toInt := by
  let per := depth/4
  let lane := axis.val+16*(k.val/per)
  let j := per*(lane/16)+4*((k.val%per)/4)
  have hl : lane<64 ∧ lane%16=axis.val := by dsimp [lane,per]; rcases shape with h|h <;> subst depth <;> omega
  have hr : (k.val%per)/4<depth/16 := by dsimp [per]; rcases shape with h|h <;> subst depth <;> omega
  have offset : j+k.val%4=k.val := by dsimp [j,lane,per]; rcases shape with h|h <;> subst depth <;> omega
  let bytes := fun i : Fin 4 => m axis.val (j+i.val)
  let word := Memory.assemble (bytes 0) (bytes 1) (bytes 2) (bytes 3)
  have reg : fragment depth base m (base+(k.val%per)/4) lane = some word.toNat := by
    simp [fragment,hl,hr,guard,word,bytes,j,per,Nat.add_assoc,show (3 : Fin 4).val=3 by rfl]
  unfold MatrixI8.element; change (do let x ← fragment depth base m (base+(k.val%per)/4) lane; guard (x<2^32); return (BitVec.ofNat 8 (x >>> (8*(k.val%4)))).toInt) = _
  rw [reg]; simp [guard,word.toNat_lt]
  let component : Fin 4 := ⟨k.val%4,by omega⟩
  have byte := Memory.byte_assemble bytes component
  change (Memory.wordByte word component.val).toBitVec.toInt = _
  rw [byte]; simp [bytes,component,offset]

-- Physical input allocations are read from the independent disassembly, not
-- decoded from the very opcode under test. Each matrix may have different banks.
private def entry (k trial : Nat) : State :=
  let first := if k==32 then 10 else 8; let second := if k==32 then 12 else 4
  let rf := fun reg l => Id.run do
    if reg<4 then return some (BitVec.ofInt 32 (c (4*(l/16)+reg) (l%16))).toNat
    if first≤reg && reg<first+k/16 then return some (packed (fun j => a (l%16) j trial) ((l/16)*(k/4)+4*(reg-first)))
    if second≤reg && reg<second+k/16 then return some (packed (fun j => b j (l%16)) ((l/16)*(k/4)+4*(reg-second)))
    return none
  {r:=fun _=>none,v:=rf,acc:=some (fun _ _=>none)}

private def runProbe (k trial : Nat) (rows : List (List Nat)) := do
  let (pc,_,issued) ← run (fun _=>none) 0x4c 0 (entry k trial) (rows.take 133)
  guard (pc==0x274 && issued.pendingAcc.isSome)
  let retired ← retireMatrix issued
  let (endPC,_,s) ← run (fun _=>none) pc 0 retired (rows.drop 133)
  guard (endPC==0x294 && s.pendingAcc.isNone); return s

def replay (dir : String) : IO Unit := do
  for (depth,rows) in [(32,mat32),(64,mat64)] do
    let file ← IO.FS.readBinFile (dir++s!"/result{depth}.bin")
    unless file.size==(depth+1)*64*16 do throw (IO.userError "incomplete MFMA capture")
    for trial in List.range (depth+1) do
      let some s := runProbe depth trial rows | throw (IO.userError s!"unsupported depth {depth}")
      for lane in List.range 64 do
        for z in List.range 4 do
          let offset := (trial*64+lane)*16+4*z
          let word := (List.range 4).foldl (fun acc i => acc ||| (file[offset+i]!.toNat <<< (8*i))) 0
          unless s.v ((if depth==32 then 4 else 12)+z) lane == some word do
            throw (IO.userError s!"MFMA mismatch depth={depth} trial={trial} lane={lane} component={z}")
    IO.println s!"MFMA K={depth}: {(depth+1)*256} retired accumulator components match MI355X"

private def completed (v acc : MatrixI8.Bank) (row : List Nat) := do
  let (_,_,inFlight) ← step (fun _ => none) 0 {r:=fun _=>none,v:=v,acc:=some acc} row
  return ← (← retireMatrix inFlight).acc

-- For arbitrary physical words, not just the corpus: the bound MFMA words
-- issue and retire the very function in the dot-product theorem.
theorem bound (v bank : MatrixI8.Bank) :
    completed v bank mat32[68]! = some (MatrixI8.writeback ⟨32,4,10,12,0⟩ v bank) ∧
    completed v bank mat64[68]! = some (MatrixI8.writeback ⟨64,4,8,4,0⟩ v bank) := ⟨rfl,rfl⟩

-- Changing only B's base gives a different valid dot (A*A rather than A*B).
example : let v : MatrixI8.Bank := fun i _ => some (if i<8 then 0x02020202 else 0x01010101)
          let get := fun row => (completed v (fun _ _=>some 0) row).bind fun bank => bank 4 0
          get mat64[68]! = some 128 ∧ get (mat64[68]!.set 1 0x04021108) = some 64 := by decide +kernel

-- No result before retirement. A drain of VM, a barrier or an early read
-- does not retire matrix work. Nor can a partial wave use the full-wave rule.
example : (do
    let word := mat64[68]!
    let (_,_,s) ← step (fun _=>none) 0 (entry 64 0) word
    return s.acc.isSome && s.pendingAcc.isSome && ((← s.acc) 4 0).isNone &&
      [[0xbf8c0f70],[0xbf8a0000],[0xd3d8400c,0x18000104]].all (fun r => (step (fun _=>none) 8 s r).isNone) &&
      (step (fun _=>none) 0 {(entry 64 0) with exec:=1} word).isNone) = some true := by decide +kernel

-- Broadcast bits and an out-of-range input tuple do not fall back to an
-- ordinary matrix instruction. A finite signed-overflow ambiguity stays unknown.
example : (MatrixI8.decode [0xd3b68104,0x04020908]).isNone ∧
    (MatrixI8.decode [0xd3b68004,0x040209ff]).isNone ∧
    (MatrixI8.component ⟨64,4,8,4,0⟩ (fun _ _=>some 0) (fun _ _=>some 0x7fffffff) 0 0).isNone := by decide +kernel

#print axioms layout
#print axioms bound
#print axioms MatrixI8.dot
end MatrixI8Replay

def main (args : List String) : IO UInt32 := do
  let [dir] := args | throw (IO.userError "expected matrix capture directory")
  MatrixI8Replay.replay dir; return 0
