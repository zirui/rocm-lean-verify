-- Model only the gfx950 raw-buffer byte count, not an entire descriptor or kernel.
private abbrev covers (remaining needed : Nat) := needed ≤ (BitVec.ofNat 32 remaining).toNat

example (remaining needed : Nat) (fits : remaining < 2^32) :
    covers remaining needed ↔ needed ≤ remaining := by simp [covers, Nat.mod_eq_of_lt fits]

-- At pid_m = 0 the first 256-row tile needs 2 MiB. Just above the wrap,
-- exactly 16 rows fit; the first byte of row 16 no longer does.
example : covers (524272*8192) (256*8192) ∧ ¬covers (524288*8192) 1 ∧
    covers (524304*8192) (16*8192) ∧ ¬covers (524304*8192) (16*8192+1) := by decide
