import OMAReductions.R_oeis_a083876_R1_H2_R1_H2_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_oeis_a083876_R1_H2_R1_H2_R1.H2 := by
  intro S
  let U (d e : ℕ) := S.filter fun t => (d*t+1).Prime ∧ (e*t+1).Prime
  let T := S.filter fun t => (if (6*t+1).Prime then 1 else 0) +
    (if (12*t+1).Prime then 1 else 0) + (if (18*t+1).Prime then 1 else 0) = (2:ℕ)
  have hsub : T ⊆ (U 6 12 ∪ U 12 18) ∪ U 18 6 := by
    intro t ht
    obtain ⟨ht,h⟩ := mem_filter.mp ht
    by_cases hx : (6*t+1).Prime <;> by_cases hy : (12*t+1).Prime <;>
      by_cases hz : (18*t+1).Prime <;> simp [U,ht,hx,hy,hz] at h ⊢
  have hb := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  change (T.card:ℤ) ≤ ((U 6 12).card:ℤ) + (U 12 18).card + (U 18 6).card
  exact_mod_cast hb
