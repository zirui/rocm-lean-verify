import GemmPackets

/-! Untrusted data emitter. The emitted file proves every block transition,
each wave's raw-ELF binding, the dispatch live-ins and the final count. -/
namespace EmitPackets
open GemmPackets RocmLeanVerify.Offset

-- Compact serialization for checkpoints only; decoding is checked by the
-- transition equality, so a truncated/out-of-range field cannot certify.
private def pack (fields : List Nat) := fields.foldr (fun x acc => x+65536*acc) 0
private def fld (n i : Nat) := n/65536^i%65536
private def slice (n : Nat) : Slice := ⟨fld n 0,fld n 1,fld n 2⟩
def cell (n : Nat) : Cell := ⟨slice n,fld n 3,fld n 4,fld n 5⟩
def reg (n : Nat) : Slice × Nat × Nat := (slice n,fld n 3,fld n 4)

private def showState (s : Snap) := Id.run do
  let array := fun xs => "#["++String.intercalate "," xs++"]"
  let cells := s.lds.toList.map fun c => s!"EmitPackets.cell {pack [c.value.arg,c.value.row,c.value.epoch,c.writer,c.vm,c.ds]}"
  let banks := s.regs.toList.map fun r => array (r.toList.map fun (v,t,p) => s!"EmitPackets.reg {pack [v.arg,v.row,v.epoch,t,p]}")
  return s!"⟨{array cells},{array banks},{reprStr s.clocks},{s.matrices}⟩"

def emit (m k x y : Nat) : IO Unit := do
  let some rows := frames m k x y | throw (IO.userError "unrecognized wave")
  let ns := s!"Route{m}_{k}_{x}_{y}"; let args := s!"{m} {k} {x} {y}"
  IO.println s!"import EmitPackets\nnamespace {ns}\nopen GemmPackets RocmLeanVerify.Offset\nset_option maxRecDepth 32768\nset_option maxHeartbeats 30000000"
  let mut state : Snap := {}; let mut names := []; let mut links := []; let mut initial := "({} : Snap)"
  for i in List.range ((rows.length+15)/16) do
    let chunk := (rows.drop (16*i)).take 16
    let some after := batch m k x y state chunk | throw (IO.userError s!"uncertified block {i}")
    let b := s!"b{i}"; let s := s!"s{i}"; let h := s!"h{i}"
    IO.println s!"private def {b} : Block := {(repr chunk).pretty 100000}"
    IO.println s!"private def {s} : Snap := {showState after}"
    IO.println s!"private theorem {h} : batch {args} {initial} {b} = some {s} := by decide +kernel"
    state := after; names := b::names; links := s!"link {h} <| "::links; initial := s
  IO.println s!"private def blocks := [{String.intercalate "," names.reverse}]"
  for w in List.range 4 do
    let some (es,rf) := start m k x y w | throw (IO.userError "unrecognized entry prefix")
    let snapshot := (List.range 512).filterMap fun i => (rf i).map (i,·)
    IO.println s!"private def pre{w} : List Packet := {(repr es).pretty 100000}"
    IO.println s!"private def rf{w} : List (Nat × Form) := {(repr snapshot).pretty 100000}"
    IO.println s!"private theorem head{w} : start {args} {w} = some (pre{w},cutRegs (start {args} {w}) rf{w}) := cut_exact (by decide +kernel)"
    IO.println s!"private theorem bind{w} : stream {args} {w} = some (projection blocks {w}) := by unfold stream; rw [head{w}]; decide +kernel"
    IO.println s!"private theorem live{w} : (GemmFlow.wave {m} {m} {k} {x} {y} {w}).map (fun (_,r) => GemmFlow.outputInputs {m} {m} {x} {y} {w} r) = some true := by decide +kernel"
  IO.println s!"theorem valid : Certified {args} := ⟨blocks,{initial},four _ bind0 bind1 bind2 bind3,four _ live0 live1 live2 live3,{String.join links.reverse}rfl,by decide⟩\nend {ns}"

end EmitPackets
