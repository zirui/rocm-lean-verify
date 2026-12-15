import ExchangeResult
import RocmLeanVerify.Lds

open ExchangeISA RocmLeanVerify

/-- `object_checked` binds these instruction blocks and table columns to the checked ELF.
    Address registers have reviewed meanings only inside this exact exchange profile. -/
def exchangeLds : IO Unit := do
  let mut pc := entryPC
  for (words, _) in blocks do
    if let [op, args] := words then
      let opcode := op / 65536
      if opcode == 0xd9be || opcode == 0xd9fe then
        let access : String × (Fin 128 → Nat) ← match args % 256 with
          | 2 => pure ("spill", fun (i : Fin 128) => 16*i.val)
          | 3 => pure ("put", off 1)
          | 0 => pure ("get", off 2)
          | _ => throw (IO.userError "unsupported exchange address register")
        let (site, base) := access
        let byteAt := fun i => base i + op % 65536
        let costs := (List.finRange 2).map fun w => b128Excess fun l =>
          byteAt ⟨64*w.val + l.val, by omega⟩ / 16
        let kind := if opcode == 0xd9be then "write" else "read"
        IO.println s!"pc={pc} {site} {kind} b128 model excess/wave={costs}"
    pc := pc + 4*words.length

#eval exchangeLds
