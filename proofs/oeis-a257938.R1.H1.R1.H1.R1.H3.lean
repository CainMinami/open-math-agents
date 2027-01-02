import OMAReductions.R_oeis_a257938_R1_H1_R1_H1_R1
import Mathlib

open Finset ArithmeticFunction

theorem OMA.solution : OMA.R_oeis_a257938_R1_H1_R1_H1_R1.H3 := by
  intro a d M E ha hd bound np
  by_cases emp : E = ∅
  · subst E
    by_cases hz : M = 0
    · simp [hz]
    have hlog : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by omega))
    rw [sum_empty]
    exact mul_nonneg (by positivity) hlog
  obtain ⟨b,hb⟩ := Finset.nonempty_iff_ne_empty.mpr emp
  have hM := bound b hb
  let S := E.filter fun e => IsPrimePow (a+d*e)
  let T := (Icc 1 M).filter fun x => IsPrimePow x ∧ ¬ x.Prime
  have hst : S.card ≤ T.card := by
    apply card_le_card_of_injOn (fun e => a+d*e)
    · intro e he
      obtain ⟨h,hp⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨le_trans ha (Nat.le_add_right a (d*e)),bound e h⟩,hp,np e h⟩
    · intro i _ j _ h
      exact Nat.mul_left_cancel hd (Nat.add_left_cancel h)
  calc
    _ = ∑ e ∈ S, vonMangoldt (a+d*e) := by
      symm
      apply sum_subset (filter_subset _ _)
      intro e he hn
      exact vonMangoldt_eq_zero_iff.mpr (fun h => hn (mem_filter.mpr ⟨he,h⟩))
    _ ≤ ∑ _e ∈ S, Real.log M := by
      apply sum_le_sum
      intro e he
      exact vonMangoldt_le_log.trans (Real.log_le_log (by positivity)
        (by exact_mod_cast bound e (mem_filter.mp he).1))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hst)
        (Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by omega)))
