import Checks

open Examples

-- A small, trusted HIP bridge. There is no parser or external candidate input.
private def statement : Op → String
  | .load => "v = input[a[0] / 16];"
  | .put => "tile[a[1] / 16] = v;"
  | .get => "v = tile[a[2] / 16];"
  | .store => "output[lane] = v;"
  | .wait .vm => "asm volatile(\"s_waitcnt vmcnt(0)\" ::: \"memory\");"
  | .wait .lds => "asm volatile(\"s_waitcnt lgkmcnt(0)\" ::: \"memory\");"
  | .barrier => "__syncthreads();"

private def kernel (name : String) (p : Plan n) (spec : Fin n → Nat) (_ : Correct p spec) : String :=
  let rows := List.ofFn fun i : Fin n =>
    "  {" ++ String.intercalate ", " [toString (p.source i), toString (p.putAt i), toString (p.getAt i)] ++ "}"
  String.intercalate "\n" ([
    s!"constexpr unsigned {name}_lanes = {n};",
    "__device__ __constant__ unsigned " ++ name ++ "_map[][3] = {",
    String.intercalate ",\n" rows ++ "};",
    "__global__ void " ++ name ++ "(const Packet *input, Packet *output) {",
    s!"  __shared__ Packet tile[{name}_lanes];",
    "  unsigned lane = threadIdx.x;",
    s!"  const unsigned *a = {name}_map[lane];",
    "  Packet v;"] ++ p.body.map (fun op => "  " ++ statement op) ++ ["}"])

def main : IO Unit := do
  IO.println (kernel "exchange" exchange identitySource exchange_checked)
  IO.println (kernel "fragment" fragment transposeSource fragment_checked)
