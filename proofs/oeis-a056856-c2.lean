import OMAStatements.S_oeis_a056856_c2

open Polynomial OMA.S_oeis_a056856_c2

private theorem weighted (w r d : ℕ) :
    (∏ i ∈ Finset.range r, (C (i + 1) + C w * X : ℕ[X])).coeff d =
      Nat.stirlingFirst (r + 1) (d + 1) * w ^ d := by
  induction r generalizing d with
  | zero =>
    cases d <;> simp [Nat.stirlingFirst, coeff_one]
  | succ r ih =>
    rw [Finset.prod_range_succ, mul_add, ← mul_assoc, coeff_add, coeff_mul_C]
    cases d with
    | zero =>
      rw [coeff_mul_X_zero, ih, Nat.stirlingFirst_succ_succ (r + 1) 0]
      simp [Nat.stirlingFirst]
      <;> ring
    | succ d =>
      rw [coeff_mul_X, coeff_mul_C, ih, ih, Nat.stirlingFirst_succ_succ (r + 1) (d + 1), pow_succ]
      ring

theorem OMA.solution : type_of% @OMA.S_oeis_a056856_c2.main := by
  intro n k _ _
  exact weighted n (n - 1) (k - 1)
