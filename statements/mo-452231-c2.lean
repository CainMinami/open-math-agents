-- corrects: mo-452231
import Mathlib

/-!
# Ind-objects with full support
Alex Kruckman's question, https://mathoverflow.net/questions/452231

A concrete criterion using only objects and arrows of C. Assign an upper bound B(S)
to each finite set S of objects, including the empty set. Choose transition arrows
for inclusions so that every nested triangle commutes. The arrows witnessing the
upper bounds need no compatibility. The index set and its order are fixed by C.
-/

namespace OMA.S_mo_452231_c2

open CategoryTheory Limits Opposite

def CoherentBounds (C : Type) [SmallCategory C] : Prop :=
  ∃ (B : Finset C → C) (t : ∀ S T : Finset C, S ⊆ T → (B S ⟶ B T)),
    (∀ S : Finset C, ∀ X ∈ S, Nonempty (X ⟶ B S)) ∧
    (∀ S, t S S (by exact le_refl S) = 𝟙 (B S)) ∧
    ∀ S T U (h : S ⊆ T) (k : T ⊆ U), t S T h ≫ t T U k = t S U (h.trans k)

theorem main : ∀ (C : Type) [SmallCategory C],
    (∃ P : Cᵒᵖ ⥤ Type, IsIndObject P ∧ ∀ X : C, Nonempty (P.obj (op X))) ↔
      CoherentBounds C := by sorry

end OMA.S_mo_452231_c2
