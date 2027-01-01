-- corrects: mo-350104
import Mathlib

/-!
https://mathoverflow.net/questions/350104

For arbitrary E and F the Verdier Hom is a directed union of stages.
Each stage is Hom(E,G) modulo the ideal of maps factoring through P.
Thus equality within a stage can be tested in T without further refinement.
-/
namespace OMA.S_mo_350104_c2

open CategoryTheory CategoryTheory.Limits

theorem main : ∀ {T Q : Type*} [Category T] [Category Q]
    [HasZeroObject T] [HasShift T ℤ] [Preadditive T]
    [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T] [IsTriangulated T]
    (P : ObjectProperty T) [P.IsTriangulated]
    (L : T ⥤ Q) [L.IsLocalization P.trW] (E F : T),
    let I := Σ G : T, {s : F ⟶ G // P.trW s}
    let stage := fun (i : I) (f : E ⟶ i.1) =>
      L.map f ≫ (Localization.isoOfHom L P.trW i.2.val i.2.property).inv
    Directed (· ⊆ ·) (fun i : I => Set.range (stage i)) ∧
    (⋃ i : I, Set.range (stage i)) = Set.univ ∧
    ∀ (i : I) (f g : E ⟶ i.1), stage i f = stage i g ↔
      ∃ (S : T) (_ : P S) (a : E ⟶ S) (b : S ⟶ i.1), f - g = a ≫ b := by
  sorry

end OMA.S_mo_350104_c2
