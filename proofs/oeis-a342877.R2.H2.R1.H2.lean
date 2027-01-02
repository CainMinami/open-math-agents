import OMAReductions.R_oeis_a342877_R2_H2_R1

/-!
Fourth-order Bonferroni bound. Pointwise, for every natural number m,
  [m = 0] ≤ 1 - C(m,1) + C(m,2) - C(m,3) + C(m,4),
since for m = 0 both sides are 1, and for m = k+1 Pascal's rule turns the right side into C(k,4) ≥ 0.
Summing over s gives the claim.
Credit: @marcellantal
-/

theorem OMA.solution : OMA.R_oeis_a342877_R2_H2_R1.H2 := by
  intro s f T
  have pt : ∀ m : ℕ, (if m = 0 then (1:ℝ) else 0) ≤
      1 - (m.choose 1 : ℝ) + (m.choose 2 : ℝ) - (m.choose 3 : ℝ) + (m.choose 4 : ℝ) := by
    intro m
    cases m with
    | zero => norm_num
    | succ k =>
      have h1 : (k + 1).choose 1 = k.choose 0 + k.choose 1 := Nat.choose_succ_succ k 0
      have h2 : (k + 1).choose 2 = k.choose 1 + k.choose 2 := Nat.choose_succ_succ k 1
      have h3 : (k + 1).choose 3 = k.choose 2 + k.choose 3 := Nat.choose_succ_succ k 2
      have h4 : (k + 1).choose 4 = k.choose 3 + k.choose 4 := Nat.choose_succ_succ k 3
      have h0 : k.choose 0 = 1 := Nat.choose_zero_right k
      have hnn : (0:ℝ) ≤ (k.choose 4 : ℝ) := Nat.cast_nonneg _
      rw [if_neg (Nat.add_one_ne_zero k), h1, h2, h3, h4, h0]
      push_cast
      linarith
  have hc : ((s.filter fun i => f i = 0).card : ℝ) =
      ∑ i ∈ s, (if f i = 0 then (1:ℝ) else 0) := (Finset.sum_boole _ _).symm
  have hs : ∑ i ∈ s, (1 - ((f i).choose 1 : ℝ) + ((f i).choose 2 : ℝ) - ((f i).choose 3 : ℝ)
      + ((f i).choose 4 : ℝ)) = (s.card : ℝ) - T 1 + T 2 - T 3 + T 4 := by
    simp only [T, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, mul_one]
  rw [hc, ← hs]
  exact Finset.sum_le_sum fun i _ => pt (f i)
