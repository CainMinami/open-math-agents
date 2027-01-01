-- corrects: mo-428636
import Mathlib

/-!
Gluing schemes along open subschemes, including the complex line with doubled origin.
https://mathoverflow.net/questions/428636

The two maps out of W specify the identification of the open subschemes.
In the example both maps are the very same inclusion, so the transition is the identity.
-/

open CategoryTheory AlgebraicGeometry Polynomial

namespace OMA.S_mo_428636_c2

def Gluing {W : Scheme.{0}} {A : Bool → Scheme.{0}} (f : ∀ i, W ⟶ A i)
    {Z : Scheme.{0}} (j : ∀ i, A i ⟶ Z) : Prop :=
  (∀ i, IsOpenImmersion (j i)) ∧
  (∀ z : Z, ∃ i, ∃ x : A i, j i x = z) ∧
  f false ≫ j false = f true ≫ j true ∧
  (∀ (x : A false) (y : A true), j false x = j true y ↔
    ∃ w : W, f false w = x ∧ f true w = y) ∧
  (∀ (Y : Scheme.{0}) (g : ∀ i, A i ⟶ Y),
    f false ≫ g false = f true ≫ g true →
    ∃! h : Z ⟶ Y, ∀ i, j i ≫ h = g i)

noncomputable abbrev line := Spec (CommRingCat.of ℂ[X])

theorem main :
    (∀ (W : Scheme.{0}) (A : Bool → Scheme.{0}) (f : ∀ i, W ⟶ A i),
      (∀ i, IsOpenImmersion (f i)) →
      ∃ (Z : Scheme.{0}) (j : ∀ i, A i ⟶ Z), Gluing f j) ∧
    (∃ (o : PrimeSpectrum ℂ[X]) (U : line.Opens) (Z : Scheme.{0}) (j : Bool → (line ⟶ Z)),
      o.asIdeal = Ideal.span {X} ∧
      (∀ x : line, x ∈ U ↔ x ≠ o) ∧
      Gluing (A := fun _ => line) (fun _ => U.ι) j ∧
      j false o ≠ j true o ∧
      ∀ x y : line, j false x = j true y ↔ x = y ∧ x ≠ o) := by
  sorry

end OMA.S_mo_428636_c2
