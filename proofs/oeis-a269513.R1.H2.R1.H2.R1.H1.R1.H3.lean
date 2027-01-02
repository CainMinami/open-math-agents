import OMAReductions.R_oeis_a269513_R1_H2_R1_H2_R1_H1_R1
import Mathlib

open Filter Finset OMA.S_oeis_a269513
open scoped Topology

theorem OMA.solution : OMA.R_oeis_a269513_R1_H2_R1_H2_R1_H1_R1.H3 := by
  classical
  intro hf D
  let r := hf.toFinset.card
  let A := ∑ i ∈ range r, |D i|
  have bound (i : ℕ) : |D i| ≤ A := by
    by_cases hi : i < r
    · exact single_le_sum (f := fun j => |D j|) (fun j _ => abs_nonneg _) (mem_range.mpr hi)
    have hz : endpoint i = 0 := Nat.nth_of_card_le hf (le_of_not_gt hi)
    have hn : ¬ ∃ p, Adjacent p 0 := by
      rintro ⟨p,hp⟩
      exact Nat.not_lt_zero p hp.2.2.1
    have hD : D i = 0 := by simp [D, hz, hn]
    rw [hD, abs_zero]
    exact sum_nonneg fun j _ => abs_nonneg _
  refine ⟨A, fun n => ?_⟩
  calc
    _ ≤ ∑ _i ∈ range n, A := sum_le_sum fun i _ => bound i
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]
