import OMAStatements.S_mo_434606_c2
import Mathlib

namespace MO434606C2

open FirstOrder Language Cardinal OMA.S_mo_434606_c2

theorem bound (L : FirstOrder.Language.{0, 0}) (T : L.Theory) (M : Type) [L.Structure M] [Countable M] :
    #(IsoTypes L T M) ≤ 𝔠 := by
  have h1 : #(IsoTypes L T M) ≤ #{S : L.Substructure M // S ⊨ T} :=
    Cardinal.mk_le_of_surjective (Quot.mk_surjective)
  have h2 : #{S : L.Substructure M // S ⊨ T} ≤ #(L.Substructure M) :=
    Cardinal.mk_le_of_injective Subtype.coe_injective
  have h3 : #(L.Substructure M) ≤ #(Set M) :=
    Cardinal.mk_le_of_injective (SetLike.coe_injective (A := L.Substructure M))
  have h4 : #(Set M) ≤ 𝔠 := by
    rw [Cardinal.mk_set, ← Cardinal.two_power_aleph0]
    exact Cardinal.power_le_power_left two_ne_zero Cardinal.mk_le_aleph0
  exact h1.trans (h2.trans (h3.trans h4))

end MO434606C2

open FirstOrder Language Cardinal OMA.S_mo_434606_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_434606_c2.main := by
  intro L T M _ _
  have hb := MO434606C2.bound L T M
  refine ⟨hb, fun hCH => ?_⟩
  rcases hb.lt_or_eq with h | h
  · left
    have h' : #(IsoTypes L T M) < Order.succ ℵ₀ := by
      rw [Cardinal.succ_aleph0]; exact hCH ▸ h
    exact Order.lt_succ_iff.1 h'
  · exact Or.inr h
