import OMAStatements.S_oeis_a361047_c2

open OMA.S_oeis_a361047_c2 PowerSeries

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a361047_c2.main) := by
  rintro ⟨⟨A, h⟩, hall⟩
  obtain ⟨k, hk⟩ := (hall A h 2 (by decide)).1.mp (by
    change A.coeff 3 % 3 = 1
    obtain ⟨h0, h1, he⟩ := h
    have e := congrArg (coeff 3) he
    simp [compPS, Finset.sum_range_succ, h0, h1, pow_succ, coeff_mul,
      Finset.Nat.antidiagonal_succ, coeff_X, derivPS] at e
    omega)
  match k with
  | 0 | 1 => simp at hk
  | k + 2 =>
    have : 3 ^ 2 ≤ (3 : ℕ) ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
