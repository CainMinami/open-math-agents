-- corrects: mo-392583
import Mathlib

namespace OMA.S_mo_392583_c2

abbrev SL (R : Type) [CommRing R] := Matrix.SpecialLinearGroup (Fin 2) R

noncomputable def point {R : Type} [CommRing R] (P : SL (MvPolynomial (Fin 4) ℤ))
    (x : Fin 4 → R) : SL R :=
  Matrix.SpecialLinearGroup.map (MvPolynomial.eval₂Hom (Int.castRingHom R) x) P

/-!
The universal matrix P gives a morphism of affine schemes A⁴_ℤ → SL₂ over ℤ.
Require it to cover all finite-ring points and to witness lifting along
Spec (ℤ/N) → Spec ℤ by integral affine coordinates.
-/
theorem main : ∃ P : SL (MvPolynomial (Fin 4) ℤ),
    (∀ (R : Type) [CommRing R] [Finite R], Function.Surjective (point (R := R) P)) ∧
    (∀ N : ℕ, 0 < N → ∀ g : SL (ZMod N), ∃ x : Fin 4 → ℤ,
      Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) (point P x) = g) ∧
    (∀ N : ℕ, 0 < N → Function.Surjective
      (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) :
        SL ℤ →* SL (ZMod N))) := by sorry

end OMA.S_mo_392583_c2
