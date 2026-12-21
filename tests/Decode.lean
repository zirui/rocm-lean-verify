import RocmLeanVerify.Encoding

open RocmLeanVerify.Encoding

private def parseTests : List Nat → Option (List (Nat × Nat))
  | [] => some [] | m::v::ts => ((m,v) :: ·) <$> parseTests ts | _ => none
private def parse (s : String) : Option Form := do
  let n::enc::c::nums := s.splitOn "\t" | none
  let w::m::v::forbidden ← nums.mapM String.toNat? | none
  guard ([1,2,4].contains w && m &&& 0xfc000000 == 0xfc000000 && v &&& m == v && m < 2^(32*w))
  return ⟨n,enc,c,w,m,v,← parseTests forbidden⟩

private def bucket (x : Nat) := (x >>> 26)%64
private def lookup (bins : Array (List Form)) (ws : List UInt32) := do
  let w ← ws.head?
  decode bins[bucket w.toNat]! ws

def main (args : List String) : IO UInt32 := do
  let [table,examples] := args | throw (IO.userError "expected XML patterns and independently disassembled cases")
  let mut bins := Array.replicate 64 ([] : List Form)
  let mut total := 0
  for line in (← IO.FS.readFile table).trim.splitOn "\n" do
    let some f := parse line | throw (IO.userError s!"invalid pattern: {line}")
    bins := bins.modify (bucket f.bits) (f :: ·); total := total+1
  for bin in bins do
    for f in bin do
      let ws := (List.range f.words).map fun i => UInt32.ofNat (f.bits >>> (32*i))
      unless lookup bins ws == some f && (lookup bins ws.dropLast).isNone do throw (IO.userError s!"witness/truncation: {f.name}/{f.encoding}/{f.condition}")
  let mut matched := 0; let mut spelling := 0
  for line in (← IO.FS.readFile examples).trim.splitOn "\n" do
    let pos::name::size::words := line.splitOn "\t" | throw (IO.userError line)
    let some ws := words.mapM String.toNat? | throw (IO.userError line)
    unless ws.all (· < 2^32) do throw (IO.userError line)
    let some f := lookup bins (ws.map UInt32.ofNat) | throw (IO.userError s!"no unique decode: {pos} {name}")
    unless size.toNat? == some f.words do throw (IO.userError s!"length: {pos} {name} {f.words}")
    if name == f.name then matched := matched+1
    else if [("V_FMA_MIX_F32","V_MAD_MIX_F32"),("V_FMA_MIXLO_F16","V_MAD_MIXLO_F16"),
        ("V_ACCVGPR_WRITE_B32","V_ACCVGPR_WRITE"),("V_ACCVGPR_READ_B32","V_ACCVGPR_READ")].contains (name,f.name) then spelling := spelling+1
    else throw (IO.userError s!"name: {pos} {name} vs {f.name}")
  IO.println s!"XML canonical/truncated pairs={total}; LLVM names and lengths={matched}; matching lengths with documented spelling difference={spelling}"
  return 0
