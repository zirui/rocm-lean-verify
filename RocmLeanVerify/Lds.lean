namespace RocmLeanVerify

/-- Model excess cycles for one full gfx950 wave executing an aligned DS b128 load/store.
    Input is a 16-byte *slot*, not a byte address. Each of its four dwords has the
    same contention as the first: bank groups are slot % 16. Count distinct slots only.
    This half-wave model has measured MI355X counterexamples; see VALIDATION.md. -/
def b128Excess (slot : Fin 64 → Nat) : Nat := Id.run do
  let mut stalls := 0
  for half in List.finRange 2 do
    let mut banks : Array (List Nat) := Array.replicate 16 []
    let mut peak := 0
    for lane in List.finRange 32 do
      let s := slot ⟨32 * half.val + lane.val, by omega⟩
      let b := s % 16
      if !banks[b]!.contains s then
        let words := s :: banks[b]!
        banks := banks.set! b words
        peak := max peak words.length
    stalls := stalls + (peak - 2)
  return stalls

end RocmLeanVerify
