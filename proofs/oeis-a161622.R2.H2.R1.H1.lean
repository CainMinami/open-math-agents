import OMAReductions.R_oeis_a161622_R2_H2_R1

/-!
# Step H1: a fourth-moment inequality

With `D = x - y` and `S = x + y`, expanding the binomial coefficients gives
`48 * Q x y + 42 * S ^ 2 - D ^ 4 = (D ^ 2 - 6 * S) ^ 2 + 6 * S ^ 2 + 22 * (x ^ 2 + y ^ 2) - 20 * x * y - 12 * S`,
and the last terms are nonnegative because `x ≤ x ^ 2` and `y ≤ y ^ 2` for natural numbers.
-/

private theorem c2 (n : ℕ) : (n.choose 2 : ℝ) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ' n 1, Nat.cast_add, ih, Nat.choose_one_right]
    push_cast
    ring

private theorem c3 (n : ℕ) : (n.choose 3 : ℝ) = n * (n - 1) * (n - 2) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ' n 2, Nat.cast_add, ih, c2]
    push_cast
    ring

private theorem c4 (n : ℕ) : (n.choose 4 : ℝ) = n * (n - 1) * (n - 2) * (n - 3) / 24 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ' n 3, Nat.cast_add, ih, c3]
    push_cast
    ring

private theorem sq_ge (n : ℕ) : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
  exact_mod_cast Nat.le_self_pow (by norm_num) n

theorem OMA.solution : OMA.R_oeis_a161622_R2_H2_R1.H1 := by
  unfold OMA.R_oeis_a161622_R2_H2_R1.H1
  intro Q x y
  simp only [Q]
  rw [c4, c4, c3, c3, c2, c2]
  have hx := sq_ge x
  have hy := sq_ge y
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg y
  generalize (x : ℝ) = u at *
  generalize (y : ℝ) = v at *
  have key : 48 * (u * (u - 1) * (u - 2) * (u - 3) / 24 + v * (v - 1) * (v - 2) * (v - 3) / 24 +
      u * (u - 1) / 2 * (v * (v - 1) / 2) - u * (u - 1) * (u - 2) / 6 * v -
      u * (v * (v - 1) * (v - 2) / 6)) + 42 * (u + v) ^ 2 - (u - v) ^ 4
      = ((u - v) ^ 2 - 6 * (u + v)) ^ 2 + 12 * (u ^ 2 - u) + 12 * (v ^ 2 - v)
        + 4 * (u - v) ^ 2 + 12 * u ^ 2 + 12 * v ^ 2 := by ring
  have h1 := sq_nonneg ((u - v) ^ 2 - 6 * (u + v))
  have h2 := sq_nonneg (u - v)
  have h3 := sq_nonneg u
  have h4 := sq_nonneg v
  linarith
