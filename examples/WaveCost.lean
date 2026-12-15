import RocmLeanVerify.Lds

/-- Replay one observed full wave of aligned b128 byte addresses, not a program proof. -/
def main (args : List String) : IO UInt32 := do
  let some bytes := args.mapM String.toNat? | return 20
  if bytes.length != 64 || !bytes.all (fun x => x < 2^32 && x % 16 == 0) then return 20
  let a := bytes.toArray
  IO.println (RocmLeanVerify.b128Excess (fun l => a[l.val]! / 16))
  return 0
