import OMAReductions.R_oeis_a057659_R1_H1_R1
import Mathlib

/-! A two-digit alphabet is a constant word plus a scaled sum of distinct powers of ten. -/

theorem OMA.solution : OMA.R_oeis_a057659_R1_H1_R1.H2 := by
  intro u v L
  induction L with
  | nil =>
    intro _
    exact ⟨∅, by simp, by simp⟩
  | cons a L ih =>
    intro h
    obtain ⟨s, hs, he⟩ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    have hsub : s.image Nat.succ ⊆ Finset.range (a :: L).length := by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_range.mpr (Nat.succ_lt_succ (Finset.mem_range.mp (hs hi)))
    have hsum : (∑ j ∈ s.image Nat.succ, 10 ^ j : ℕ) = 10 * ∑ j ∈ s, 10 ^ j := by
      rw [Finset.sum_image Nat.succ_injective.injOn, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [pow_succ']
    rcases h a (by simp) with ha | ha
    · refine ⟨s.image Nat.succ, hsub, ?_⟩
      rw [Nat.ofDigits_cons, List.length_cons, pow_succ, hsum, ha]
      linear_combination 10 * he
    · refine ⟨insert 0 (s.image Nat.succ), Finset.insert_subset_iff.mpr ⟨by simp, hsub⟩, ?_⟩
      rw [Nat.ofDigits_cons, List.length_cons, pow_succ, Finset.sum_insert (by simp),
        hsum, ha, pow_zero]
      linear_combination 10 * he
