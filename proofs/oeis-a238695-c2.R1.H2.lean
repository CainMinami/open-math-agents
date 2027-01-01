import OMAReductions.R_oeis_a238695_c2_R1

-- Step oeis-a238695-c2.R1.H2: hypothesis H2 of reduction oeis-a238695-c2.R1
-- Credit: @thatoneguy006
-- H2 := ∀ n m : ℕ, 0 < n → n ≤ m →     (n.factorial : ℝ) * (∑ k ∈ Finset.Ico n m, (1 / (k.factorial : ℝ))) ≤ 2

theorem OMA.solution : OMA.R_oeis_a238695_c2_R1.H2 := by
  intro n m hn hnm
  have pos (k : ℕ) : (0 : ℝ) < k.factorial := by
    exact_mod_cast Nat.factorial_pos k
  have bound : (∑ k ∈ Finset.Ico n m, 1 / (k.factorial : ℝ)) +
      2 / (m.factorial : ℝ) ≤ 2 / (n.factorial : ℝ) := by
    induction m, hnm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have step : 2 / ((m+1).factorial : ℝ) ≤ 1 / (m.factorial : ℝ) := by
        apply (div_le_div_iff₀ (pos (m+1)) (pos m)).mpr
        rw [one_mul]
        have h : 2 * m.factorial ≤ (m+1).factorial := by
          rw [Nat.factorial_succ]
          exact Nat.mul_le_mul_right _ (by omega)
        exact_mod_cast h
      rw [Finset.sum_Ico_succ_top hm, add_assoc]
      refine le_trans (add_le_add le_rfl (add_le_add le_rfl step)) ?_
      rw [show 1 / (m.factorial : ℝ) + 1 / m.factorial =
        2 / m.factorial by ring]
      exact ih
  rw [mul_comm]
  apply (le_div_iff₀ (pos n)).mp
  exact le_trans (le_add_of_nonneg_right (div_nonneg (by norm_num) (pos m).le)) bound
