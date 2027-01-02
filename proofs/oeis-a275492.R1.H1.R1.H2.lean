import OMAReductions.R_oeis_a275492_R1_H1_R1
import Mathlib

open Finset ArithmeticFunction

theorem OMA.solution : OMA.R_oeis_a275492_R1_H1_R1.H2 := by
  intro M S hM rangeS small lower
  by_contra! miss
  let D := S.filter fun x => IsPrimePow x ∧ ¬ x.Prime
  apply lower.not_ge
  calc
    _ = ∑ x ∈ D, vonMangoldt x := by
      symm
      apply sum_subset (filter_subset _ _)
      intro x hx hn
      exact vonMangoldt_eq_zero_iff.mpr (fun hp => hn (mem_filter.mpr ⟨hx,hp,miss x hx⟩))
    _ ≤ ∑ _x ∈ D, Real.log M := by
      apply sum_le_sum
      intro x hx
      obtain ⟨hl,hu⟩ := rangeS x (mem_filter.mp hx).1
      exact vonMangoldt_le_log.trans (Real.log_le_log (by positivity) (by exact_mod_cast hu))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr small)
        (Real.log_nonneg (by exact_mod_cast hM))
