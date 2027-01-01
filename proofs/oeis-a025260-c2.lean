import OMAStatements.S_oeis_a025260_c2

/-! Adapted from proofs/oeis-a025260.lean in open-math-agents.
Expand the first four coefficients and the general convolution in a single case split. Eliminate the quadratic term using the derivative and recover the desired coefficient by a linear combination of the coefficient identities.
Based on the earlier proof in the Left to Solve repository. -/
open PowerSeries Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a025260_c2.main := by
  intro a h1 h2 h3 h n hn
  split
  · subst n
    have h4 := h 4 (by decide)
    have h5 := h 5 (by decide)
    norm_num [show Finset.Icc 1 (4 - 3 : ℕ) = {1} by decide,
      show Finset.Icc 1 (5 - 3 : ℕ) = {1, 2} by decide,
      show Finset.Icc 1 (1 : ℕ) = {1} by decide,
      show Finset.Icc 1 (2 : ℕ) = {1, 2} by decide, h1, h2, h3] at h4 h5 ⊢
    linarith
  obtain (_|_|_|_|_|_|m) := n
  repeat lia
  let B := mk (a <| · + 1)
  have H n : a (n + 4) = ∑ x ∈ range (n + 1), a (x + 1) * a (n + 2 - x + 1) := by
    rw [h _ le_add_self]
    apply sum_nbij' (· - 1) (· + 1) <;> grind
  have w : X * (X * (B * B)) = X * (B + X * (B + B - X * (B + B))) - (X + X + X * (X * X - X - X)) := by
    ext (_ | _ | _ | _ | n) <;> simp [B, H, *, coeff_mul _ B, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, coeff_X] <;> ring
  have g := congr(d⁄dX ℚ $w)
  simp at g
  set D := d⁄dX ℚ B
  have E := congrArg (coeff (m + 6)) (by linear_combination X * ((2 * X * B + 2 * X ^ 2 - 1 - 2 * X) * g - (4 * B + 4 * X * D + 8 * X - 4) * w) : X * (B + X * (D + X * (X * (6 • B + 8 • D + X * (X * (4 • D) - 4 • B - 12 • D)) - 4 • D) - 2 • B)) = 2 • X + 15 • X ^ 3 + 2 • X ^ 5 - 8 • X ^ 2 - 6 • X ^ 4)
  simp [B, D, coeff_derivative, coeff_X, coeff_X_pow, -nsmul_eq_mul] at E ⊢
  linear_combination E
