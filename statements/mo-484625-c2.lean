-- corrects: mo-484625
import Mathlib

namespace OMA.S_mo_484625_c2

open CategoryTheory MonoidalCategory

/-!
Use the bidirected quiver with one arrow per edge in each direction.
We take the full subcategory of rank-one integral representations admitting
the displayed nonnegative arrow matrices, and give it a divisor grading
modulo chip firing. Morphisms preserve the grading. Tensor is pointwise.
The final assertion treats ordinary signed rank-one representations without
a grading, using the vertex equations for an isomorphism to the unit.
-/

variable {n : ℕ}

abbrev Arrow (e : Fin n → Fin n → ℕ) := Σ i j, Fin (e i j)

def fire (e : Fin n → Fin n → ℕ) (v w : Fin n) : ℤ :=
  (if w = v then ∑ j, (e v j : ℤ) else 0) - (e v w : ℤ)

def principal (e : Fin n → Fin n → ℕ) :=
  AddSubgroup.closure (Set.range (fire e))

def laplace (e : Fin n → Fin n → ℕ) (f : Fin n → ℤ) (i : Fin n) : ℤ :=
  ∑ j, (e i j : ℤ) * (f i - f j)

def degreeZero (n : ℕ) : AddSubgroup (Fin n → ℤ) where
  carrier := {x | ∑ v, x v = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change ∑ v, (a v + b v) = 0
    rw [Finset.sum_add_distrib, ha, hb, add_zero]
  neg_mem' := by
    intro a ha
    change ∑ v, -(a v) = 0
    rw [Finset.sum_neg_distrib, ha, neg_zero]

structure GrRep (e : Fin n → Fin n → ℕ) {A : Type} [AddCommGroup A] (P : AddSubgroup A) where
  div : A
  maps : Arrow e → ℕ

variable {e : Fin n → Fin n → ℕ} {A : Type} [AddCommGroup A]

def line (e : Fin n → Fin n → ℕ) (P : AddSubgroup A) (a : A) : GrRep e P := ⟨a, 1⟩

def product {P : AddSubgroup A} (X Y : GrRep e P) : GrRep e P := ⟨X.div + Y.div, X.maps * Y.maps⟩

def intertwines (P : AddSubgroup A) (X Y : GrRep e P) (f : Fin n → ℤ) : Prop :=
  (X.div - Y.div ∉ P → f = 0) ∧
  ∀ a : Arrow e, X.maps a * f a.2.1 = f a.1 * Y.maps a

def invertible {C : Type} [Category.{0} C] [MonoidalCategory C] (X : C) : Prop :=
  ∃ Y : C, Nonempty (X ⊗ Y ≅ 𝟙_ C)

def realizes (e : Fin n → Fin n → ℕ) (A : Type) [AddCommGroup A] (P : AddSubgroup A) : Prop :=
  ∃ (_ : Category.{0} (GrRep e P)) (_ : Preadditive (GrRep e P))
    (_ : MonoidalCategory (GrRep e P)) (_ : MonoidalPreadditive (GrRep e P))
    (_ : SymmetricCategory (GrRep e P))
    (ev : ∀ X Y : GrRep e P, (X ⟶ Y) →+ (Fin n → ℤ)),
    (∀ X Y, Function.Injective (ev X Y)) ∧
    (∀ X Y f, f ∈ Set.range (ev X Y) ↔ intertwines P X Y f) ∧
    (∀ X, ev X X (𝟙 X) = 1) ∧
    (∀ X Y Z f g, ev X Z (f ≫ g) = ev X Y f * ev Y Z g) ∧
    (∀ X Y Z W f g, ev (X ⊗ Z) (Y ⊗ W) (f ⊗ₘ g) = ev X Y f * ev Z W g) ∧
    (𝟙_ (GrRep e P) = line e P 0) ∧
    (∀ X Y : GrRep e P, X ⊗ Y = product X Y) ∧
    (∀ X : GrRep e P, invertible X ↔ X.maps = 1) ∧
    (∀ a b : A, Nonempty (line e P a ≅ line e P b) ↔ a - b ∈ P) ∧
    (Nonempty (Arrow e) → ∃ X : GrRep e P, 𝟙 X ≠ 0 ∧ ¬ invertible X)

def trivialRep (x : Arrow e → ℤ) : Prop :=
  ∃ u : Fin n → ℤ, (∀ i, IsUnit (u i)) ∧ ∀ a : Arrow e, x a * u a.2.1 = u a.1

theorem main : ∀ (n : ℕ) (e : Fin n → Fin n → ℕ), (∀ i j, e i j = e j i) →
    (∀ d, d ∈ principal e ↔ ∃ f, laplace e f = d) ∧
    principal e ≤ degreeZero n ∧
    realizes e (Fin n → ℤ) (principal e) ∧
    realizes e (degreeZero n) ((principal e).comap (degreeZero n).subtype) ∧
    (∀ x : Arrow e → ℤ, (∃ y, trivialRep (x * y)) ↔
      (∀ a, IsUnit (x a)) ∧ x * x = 1) := by sorry

end OMA.S_mo_484625_c2
