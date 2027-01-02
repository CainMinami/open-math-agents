import OMAReductions.R_oeis_a317190_R1_H2_R1_H1_R1_H3_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_oeis_a317190_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro x C inst t
  let f := fun n => if C n then (1 : ℝ) else 0
  let d := fun n => x n + f n
  have nn (n : ℕ) : 0 ≤ f n := by unfold f; split <;> norm_num
  have card : ∑ i ∈ Icc 1 t, f i = (((Icc 1 t).filter C).card : ℝ) := by
    unfold f
    rw [← sum_filter]
    simp
  have left : ∑ n ∈ Ico 1 t, f n ≤ ∑ n ∈ Icc 1 t, f n := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro i hi
      simp only [mem_Ico] at hi
      exact mem_Icc.mpr ⟨hi.1, hi.2.le⟩
    · exact fun i _ _ => nn i
  have right : ∑ n ∈ Ico 1 t, f (n+1) ≤ ∑ n ∈ Icc 1 t, f n := by
    rw [sum_Ico_add' f 1 t 1]
    apply sum_le_sum_of_subset_of_nonneg
    · intro i hi
      simp only [mem_Ico] at hi
      exact mem_Icc.mpr (by omega)
    · exact fun i _ _ => nn i
  change (∑ n ∈ Ico 1 t, |x (n+1) - x n|) ≤
    (∑ n ∈ Ico 1 t, |d (n+1) - d n|) + 2 * (((Icc 1 t).filter C).card : ℝ)
  calc
    _ ≤ ∑ n ∈ Ico 1 t, (|d (n+1) - d n| + (f n + f (n+1))) := by
      refine sum_le_sum fun n _ => ?_
      have h := le_abs_self (d (n+1) - d n)
      have g := neg_le_abs (d (n+1) - d n)
      dsimp only [d] at h g ⊢
      exact abs_le.mpr ⟨by linarith [nn n], by linarith [nn (n+1)]⟩
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib, ← card, two_mul]
      exact add_le_add le_rfl (add_le_add left right)
