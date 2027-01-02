import OMAReductions.R_oeis_a014076_R1_H1_R1_H1_R1
import Mathlib

/-! Telescope the difference of the actual and model products in increasing order. -/

open Finset

namespace ShiftSieve

theorem prod_delta (S : Finset ℕ) (f g : ℕ → ℝ) :
    (∏ q ∈ S, f q) - (∏ q ∈ S, g q) =
    ∑ q ∈ S, (∏ r ∈ S with r < q, f r) * (f q - g q) *
      (∏ r ∈ S with q < r, g r) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S ha ih =>
    have hna : a ∉ S := fun h => (lt_irrefl a) (ha a h)
    have hlo : (insert a S).filter (fun r => r < a) = S := by
      rw [filter_insert, if_neg (lt_irrefl a), filter_eq_self.mpr ha]
    have hhi : (insert a S).filter (fun r => a < r) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro r hr
      rcases mem_insert.mp hr with rfl | h
      · exact lt_irrefl _
      · exact not_lt_of_gt (ha _ h)
    rw [prod_insert hna, prod_insert hna, sum_insert hna, hlo, hhi, prod_empty]
    calc
      _ = (∏ r ∈ S, f r) * (f a - g a) * 1 +
          ((∏ r ∈ S, f r) - (∏ r ∈ S, g r)) * g a := by ring
      _ = _ := by
        rw [ih, sum_mul]
        congr 1
        refine sum_congr rfl fun q hq => ?_
        have hqa := ha q hq
        rw [filter_insert, if_neg (not_lt_of_gt hqa), filter_insert, if_pos hqa,
          prod_insert (fun h => hna (mem_filter.mp h).1)]
        ring

theorem split_count : ∀ (P S : Finset ℕ) (f : ℕ → ℕ → ℝ) (g : ℕ → ℝ),
    (∑ p ∈ P, ∏ q ∈ S, f p q) = (P.card : ℝ) * (∏ q ∈ S, g q) +
      ∑ q ∈ S, (∑ p ∈ P, (∏ r ∈ S with r < q, f p r) * (f p q - g q)) *
        (∏ r ∈ S with q < r, g r) := by
  intro P S f g
  rw [add_comm, ← sub_eq_iff_eq_add]
  have hc : (P.card : ℝ) * (∏ q ∈ S, g q) = ∑ _p ∈ P, ∏ q ∈ S, g q := by simp
  rw [hc, ← sum_sub_distrib]
  simp_rw [prod_delta S]
  rw [sum_comm]
  exact sum_congr rfl fun q _ => (sum_mul _ _ _).symm

end ShiftSieve

theorem OMA.solution : OMA.R_oeis_a014076_R1_H1_R1_H1_R1.H2 := ShiftSieve.split_count
