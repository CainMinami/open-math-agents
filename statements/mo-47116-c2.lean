-- corrects: mo-47116
import Mathlib
namespace OMA.S_mo_47116_c2
open FirstOrder AlgebraicGeometry CategoryTheory Opposite
inductive Rel : ℕ → Type
  | ext : Rel 2
  | same : Rel 2
  | apart : Rel 2
  | add : Rel 3
  | mul : Rel 3
def L : Language := ⟨fun _ => Empty, Rel⟩
abbrev Sec (X : Scheme.{0}) := Σ U : X.Opens, X.presheaf.obj (op U)
instance sections (X : Scheme.{0}) : L.Structure (Sec X) where
  funMap f := nomatch f
  RelMap := fun {n} (r : Rel n) => match r with
    | .ext => fun a => ∃ h : (a 1).1 ≤ (a 0).1,
        X.presheaf.map (homOfLE h).op (a 0).2 = (a 1).2
    | .same => fun a => (a 0).1 = (a 1).1
    | .apart => fun a => Disjoint (a 0).1 (a 1).1
    | .add => fun a => ∃ U : X.Opens, ∃ x y : X.presheaf.obj (op U),
        a 0 = ⟨U,x⟩ ∧ a 1 = ⟨U,y⟩ ∧ a 2 = ⟨U,x+y⟩
    | .mul => fun a => ∃ U : X.Opens, ∃ x y : X.presheaf.obj (op U),
        a 0 = ⟨U,x⟩ ∧ a 1 = ⟨U,y⟩ ∧ a 2 = ⟨U,x*y⟩

/-! Disjointness is a definitional expansion of the proposed language.
Domain inclusion is witnessed by an extension between representatives,
and disjoint domains have only least domains as common lower bounds. -/
def schemeTheory : L.Theory := {φ | ∀ X : Scheme.{0}, Sec X ⊨ φ}

/-- Even the full common theory admits a countable unintended model,
elementarily equivalent to the partial sections of an affine scheme. -/
theorem main : ∃ (M : Type) (_ : L.Structure M), Countable M ∧
    M ⊨ schemeTheory ∧
    (M ≅[L] Sec (Spec (CommRingCat.of (ℕ → ℤ)))) ∧
    ∀ X : Scheme.{0}, ¬ Nonempty (M ≃[L] Sec X) := by sorry

end OMA.S_mo_47116_c2
