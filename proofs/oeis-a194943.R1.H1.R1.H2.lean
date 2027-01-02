import OMAReductions.R_oeis_a194943_R1_H1_R1
import Mathlib

/-! Double-count prime patterns and apply the odd Bonferroni inequality. -/

open OMA.S_oeis_a194943 Filter Real Finset

theorem OMA.solution : OMA.R_oeis_a194943_R1_H1_R1.H2 := by
  intro U I P _ r h
  by_contra hn
  push Not at hn
  have hc (j : ℕ) :
      (∑ t ∈ powersetCard j I, ((U.filter fun b => ∀ k ∈ t, P b k).card : ℤ)) =
      ∑ b ∈ U, (((I.filter (P b)).card.choose j) : ℤ) := by
    simp only [← sum_boole]
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    have he : (powersetCard j I).filter (fun t => ∀ k ∈ t, P b k) =
        powersetCard j (I.filter (P b)) := by
      ext t
      simp only [mem_filter, mem_powersetCard, subset_iff]
      grind
    rw [sum_boole, he, card_powersetCard]
  simp_rw [hc, mul_sum] at h
  rw [sum_comm] at h
  apply (not_le_of_gt h)
  refine sum_nonpos fun b hb => ?_
  obtain ⟨k,hk,hp⟩ := hn b hb
  have hpos : 0 < (I.filter (P b)).card := card_pos.mpr ⟨k,mem_filter.mpr ⟨hk,hp⟩⟩
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  rw [hm, Int.alternating_sum_range_choose_eq_choose, pow_succ, pow_mul, neg_one_sq, one_pow]
  simp
