import RocmLeanVerify.Ingress
import RocmLeanVerify.Packed

/-! A full active lane after an ordered burst of raw-buffer VM reads. Retiring
word `a` supplies the immutable input at byte address `a`. A packed ALU op is
not allowed to read/clobber a still-pending destination. Scalar address state
is unchanged in this straight-line FP/store region. -/
namespace RocmLeanVerify.VMStore
open Ingress Packed

abbrev Write := Nat × Term

def run (s : Ingress.State) (lane : Fin 64) (pc : Nat) (q : List PendingLoad)
    (rf : Nat → Option Term) (modified : List Nat) : List (List Nat) → Option (List Write)
  | [] => some []
  | row :: rest => do
    guard (s.exec == -1)
    let w :: ws := row | none
    let next := pc+4*row.length
    let free := fun i n => q.all fun p => i+n≤p.dest || p.dest+p.count≤i
    if w/16 == 0xbf8c0f7 && ws.isEmpty then
      let n := q.length-w%16
      let done_ := q.take n
      let r := done_.foldl (install (fun a => some (.live a))) (fun i _ => rf i)
      let changed := done_.flatMap fun p => (List.range p.count).map (p.dest+·)
      return ← run s lane next (q.drop n) (fun i => r i lane.val) (changed++modified) rest
    let [lo] := ws | none
    let d := w%256
    if w/4096==0xe07c1 then -- raw buffer_store_dwordx4; addressing fields match load
      let addrReg := lo%256; let data := lo/256%256
      guard (q.isEmpty && !modified.contains addrReg)
      let a ← storeAddress s lane row
      let writes ← (List.range 4).mapM fun j => do return (a+4*j, ← rf (data+j))
      return writes ++ (← run s lane next q rf modified rest)
    let pk ← PackedOp.decode w lo
    -- Unknown source registers cannot share a placeholder and thereby prove equality.
    guard (free d 2 && (pk.operands false ++ pk.operands true).all (fun (i,_) =>
      i==242 || (i≥256 && free (i-256) 1 && (rf (i-256)).isSome)))
    let input := fun i => ((rf (i-256)).getD (.opaqueAt pc))
    let out ← Packed.replay pc input row
    return ← run s lane next q (fun i => if i==d || i==d+1 then some (out (256+i)) else rf i)
      (d::(d+1)::modified) rest

end RocmLeanVerify.VMStore
