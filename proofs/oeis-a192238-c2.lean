import OMAStatements.S_oeis_a192238_c2

open OMA.S_oeis_a192238_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a192238_c2.main := by
  constructor
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
    simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega, product, step,
      Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    ring
  · intro h
    have bad := h 3 (by decide)
    exact (by decide : (2 : ℤ) ≠ 0) bad
