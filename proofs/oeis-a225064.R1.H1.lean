import OMAReductions.R_oeis_a225064_R1

open OMA.S_oeis_a225064

theorem OMA.solution : OMA.R_oeis_a225064_R1.H1 := by
  have hdig : ∀ n : ℕ, digit n < 10 := fun n => by
    unfold digit; exact Nat.mod_lt _ (by omega)
  have hfrac : 0 ≤ fracTower ∧ fracTower < 1 :=
    ⟨Int.fract_nonneg tower, Int.fract_lt_one tower⟩
  have htower : 12 < Real.exp (Real.exp 1) := by
    have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have hmono : Real.exp (2.7 : ℝ) < Real.exp (Real.exp 1) :=
      Real.exp_lt_exp.mpr (by linarith)
    have h12 : (12 : ℝ) < Real.exp (2.7 : ℝ) := by
      have h9 : (2.7 : ℝ) = ((3 : ℕ) : ℝ) * (0.9 : ℝ) := by norm_num
      rw [h9, Real.exp_nat_mul]
      have hquad : (2.305 : ℝ) ≤ Real.exp (0.9 : ℝ) := by
        have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.9) 3
        simp [Finset.sum_range_succ, Nat.factorial] at hsum
        linarith
      have hpow : (2.305 : ℝ) ^ 3 ≤ Real.exp (0.9 : ℝ) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) hquad 3
      linarith [show (12 : ℝ) < (2.305 : ℝ) ^ 3 by norm_num]
    linarith
  refine ⟨hdig, hfrac, htower, fun hno ⟨p, hp0, N, hper⟩ => hno ?_⟩
  refine ⟨2 * p, by omega, ⟨p, by ring⟩, max N 1, Nat.le_max_right N 1, fun n hn => ?_⟩
  have hN : N ≤ n := le_trans (Nat.le_max_left N 1) hn
  rw [show n + 2 * p = (n + p) + p from by ring, hper (n + p) (by omega), hper n hN]
