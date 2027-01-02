import OMAStatements.S_oeis_a157002


open PowerSeries OMA.S_oeis_a157002 in
-- Differentiate the convolution identity, then eliminate the quadratic term.
theorem OMA.solution : type_of% @OMA.S_oeis_a157002.main := by
  intro n hn
  obtain ⟨m,rfl⟩ := le_iff_exists_add'.mp hn
  let F := PowerSeries.mk a
  have w : F = 1 + X * (F * F - 1 + X * (F * F)) := by
    ext (_|_|n) <;> simp [a, F, coeff_mul _ (mk a), Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range]
  have h := congr(d⁄dX ℤ $w)
  simp at h
  let U := d⁄dX ℤ (X * F)
  have E : X * (X * (3 • U - 3 • F + X * (4 • U + 2 • F + X * (6 • F - 4 • U + X * (2 • F - 4 • U)))) - U) = 3 • X^3 - X := by
    simp [U]
    grind
  apply_fun coeff (m+5) at E
  simp [F, U, coeff_derivative, coeff_X, -nsmul_eq_mul, -Derivation.leibniz] at E ⊢
  linarith
