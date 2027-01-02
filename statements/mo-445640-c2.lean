-- corrects: mo-445640
import Mathlib

/-!
Proving Zariski descent, https://mathoverflow.net/questions/445640
Credit: @pankajarm
The reduction asked about, for presheaves of sets on the opens of any topological space (for example
the Zariski space `Spec R`): `F` satisfies the sheaf condition for every finite open cover if and only if
`F(∅)` is a point and `F` glues uniquely along every binary cover `U ∪ V` (the square
`F(U ∪ V) → F(U), F(V) → F(U ∩ V)` is a pullback). The proof is the induction of Achim Krause's answer,
splitting off the last open of the cover. This is a partial answer: it treats set-valued presheaves and
finite covers; presheaves of ∞-categories, Čech nerves and infinite covers are not covered.
-/

namespace OMA.S_mo_445640_c2

open CategoryTheory TopologicalSpace Opposite

/-- Unique gluing along every binary cover `U ∪ V`. -/
def BinaryGluing {X : Type} [TopologicalSpace X] (F : (Opens X)ᵒᵖ ⥤ Type) : Prop :=
  ∀ (U V : Opens X) (s : F.obj (op U)) (t : F.obj (op V)),
    F.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op s = F.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op t →
    ∃! u : F.obj (op (U ⊔ V)),
      F.map (homOfLE (le_sup_left : U ≤ U ⊔ V)).op u = s ∧
      F.map (homOfLE (le_sup_right : V ≤ U ⊔ V)).op u = t

/-- The sheaf condition for every open `W` and every finite family of opens `U i ⊆ W` covering `W`. -/
def FiniteSheaf {X : Type} [TopologicalSpace X] (F : (Opens X)ᵒᵖ ⥤ Type) : Prop :=
  ∀ (W : Opens X) (n : ℕ) (U : Fin n → Opens X) (hU : ∀ i, U i ≤ W), W ≤ ⨆ i, U i →
    ∀ s : ∀ i, F.obj (op (U i)),
      (∀ i j, F.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (s i) =
        F.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (s j)) →
      ∃! u : F.obj (op W), ∀ i, F.map (homOfLE (hU i)).op u = s i

theorem main : ∀ (X : Type) [TopologicalSpace X] (F : (Opens X)ᵒᵖ ⥤ Type),
    FiniteSheaf F ↔ ((∃ x : F.obj (op ⊥), ∀ y, y = x) ∧ BinaryGluing F) := by
  sorry

end OMA.S_mo_445640_c2
