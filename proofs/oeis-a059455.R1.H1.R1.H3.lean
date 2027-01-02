import OMAReductions.R_oeis_a059455_R1_H1_R1
import Mathlib

/-! Sum a dyadic estimate by induction on the endpoint. -/

namespace Prefix59455
open Finset

lemma cumulative (B X : ℕ) (S : Finset ℕ)
    (hb : ∀ N ≤ X, B < N → (S ∩ Ico N (2*N)).card^2 < N)
    (t : ℕ) (ht : t ≤ X) :
    ∃ u : ℕ, u^2 ≤ 64*t ∧ (S ∩ range t).card ≤ 2*B+2+u := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases h : t ≤ 2*B+2
    · refine ⟨0,by simp,?_⟩
      have := card_le_card (inter_subset_right (s₁ := S) (s₂ := range t))
      rw [card_range] at this
      omega
    let m := (t+1)/2
    have hm : m < t := by dsimp [m]; omega
    obtain ⟨u,hu,hprev⟩ := ih m hm (by omega)
    let v := (S ∩ Ico m (2*m)).card
    have hv : v^2 < m := hb m (by omega) (by dsimp [m]; omega)
    have hsub : S ∩ range t ⊆ S ∩ range m ∪ S ∩ Ico m (2*m) := by
      intro i hi
      obtain ⟨hiS,hit⟩ := mem_inter.mp hi
      have := mem_range.mp hit
      by_cases him : i < m
      · exact mem_union_left _ (mem_inter.mpr ⟨hiS,mem_range.mpr him⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hiS,mem_Ico.mpr
          ⟨le_of_not_gt him,by dsimp [m]; omega⟩⟩)
    refine ⟨u+v,?_,?_⟩
    · have aux : (u+v)^2 ≤ 81*m := by
        nlinarith [sq_nonneg ((u:ℤ)-8*v)]
      have : 81*m ≤ 64*t := by dsimp [m]; omega
      exact aux.trans this
    · have := (card_le_card hsub).trans (card_union_le _ _)
      unfold v at *
      omega

end Prefix59455

theorem OMA.solution : OMA.R_oeis_a059455_R1_H1_R1.H3 := by
  intro B X S hsub hb
  have h := Prefix59455.cumulative B X S hb X le_rfl
  rwa [Finset.inter_eq_left.mpr hsub] at h