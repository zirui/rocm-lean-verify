import RocmLeanVerify.Ingress

open RocmLeanVerify.Ingress

private def numbers (s : String) := (s.splitOn ",").mapM String.toNat?

-- An unsupported SDWA modifier or selector must not silently retain the low word.
example : (RocmLeanVerify.Compare.decode 0x7d9408f9 [0x06158002]).isNone ∧
    (RocmLeanVerify.Compare.decode 0x7d9408f9 [0x06078002]).isNone ∧
    RocmLeanVerify.Compare.select 0x80001234 (some 13) = 0xffff8000 := by decide

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected generated compare cases")
  let mut count := 0
  for line in (← IO.FS.readFile path).trim.splitOn "\n" do
    let [row,active,mode,d,expect,execute,a,b] := line.splitOn "\t" | throw (IO.userError line)
    let some [mask,den,dst,vcc,ex] := [active,mode,d,expect,execute].mapM String.toNat? | throw (IO.userError line)
    let some code := numbers row | throw (IO.userError line)
    let some xs := numbers a | throw (IO.userError line)
    let some ys := numbers b | throw (IO.userError line)
    let v := fun i lane => if 2≤i && i<6 then do
      let x ← if i<4 then xs[lane]? else ys[lane]?
      return if i%2==0 then x%2^32 else x/2^32
      else none
    let s : State := { r:=fun i => if i==106 || i==107 then some 0xffffffff else none, v:=v,
                       vcc:=some true, exec:=.ofNat 64 mask, fpMode:=some (if den==1 then 0xf0 else 0) }
    let some (pc,none,out) := step (fun _ => none) 0 s code | throw (IO.userError s!"unsupported {row}")
    unless pc==4*code.length && out.r dst==some (vcc%2^32) && out.r (dst+1)==some (vcc/2^32) &&
        out.exec.toNat==ex && (dst==106 || (out.r 106==s.r 106 && out.r 107==s.r 107)) do
      throw (IO.userError s!"mismatch {row} mode={mode} active={active} expected={vcc}/{ex}")
    count := count+1
  IO.println s!"compare steps checked: {count}"
  return 0
