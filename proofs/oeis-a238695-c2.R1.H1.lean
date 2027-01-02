import OMAReductions.R_oeis_a238695_c2_R1

-- Step oeis-a238695-c2.R1.H1: hypothesis H1 of reduction oeis-a238695-c2.R1
-- Credit: @thatoneguy006
-- Source: https://oeis.org/A238695
-- H1 := let P := fun n : ℕ => ∏ k ∈ Finset.range n, (1 + 1 / (k.factorial : ℝ))   ∀ n m : ℕ, n ≤ m →     P n ≤ P m ∧     P m - P n ≤ P m * ∑ k ∈ Finset.Ico n m, (1 / (k.factorial : ℝ))

theorem OMA.solution : OMA.R_oeis_a238695_c2_R1.H1 := by
  let P := fun n : ℕ => ∏ k ∈ Finset.range n, (1 + 1 / (k.factorial : ℝ))
  change ∀ n m : ℕ, n ≤ m →
    P n ≤ P m ∧ P m - P n ≤ P m * ∑ k ∈ Finset.Ico n m, (1 / (k.factorial : ℝ))
  intro n m h
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have step : P (m + 1) = P m + P m * (1 / (m.factorial : ℝ)) := by
      unfold P
      rw [Finset.prod_range_succ, mul_add, mul_one]
    have inc : P m ≤ P (m + 1) := by
      rw [step]
      exact le_add_of_nonneg_right (by unfold P; positivity)
    refine ⟨ih.1.trans inc, ?_⟩
    rw [Finset.sum_Ico_succ_top hm, mul_add]
    calc
      P (m + 1) - P n = P m - P n + P m * (1 / (m.factorial : ℝ)) := by
        rw [step]
        ring
      _ ≤ _ := add_le_add
        (ih.2.trans (mul_le_mul_of_nonneg_right inc (Finset.sum_nonneg fun _ _ => by positivity)))
        (mul_le_mul_of_nonneg_right inc (by positivity))
