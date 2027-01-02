-- corrects: mo-361019
import Mathlib

/-!
https://mathoverflow.net/questions/361019

Write ℂ[x,y,z] as (ℂ[x])[y,z]. For each prescribed determinant a,
the relative one-form P dQ - a y dz must be exact, and conversely.
The second part gives scaled Nagata maps with arbitrary determinant.
-/
namespace OMA.S_mo_361019_c2
open MvPolynomial

abbrev Plane (R : Type) [CommRing R] := MvPolynomial (Fin 2) R

noncomputable def jacobian {R : Type} [CommRing R] (P Q : Plane R) : Plane R :=
  pderiv 0 P * pderiv 1 Q - pderiv 1 P * pderiv 0 Q

def Description (R : Type) [CommRing R] : Prop :=
  (∀ (P Q : Plane R) (a : R), jacobian P Q = C a ↔
    ∃ H : Plane R, pderiv 0 H = P * pderiv 0 Q ∧
      pderiv 1 H = P * pderiv 1 Q - C a * X 0) ∧
  (∀ (a b : R), let y : Plane R := X 0
                let z : Plane R := X 1
                let t := C b * y + z ^ 2
                jacobian (C a * (y - 2 * z * t - C b * t ^ 2)) (z + C b * t) = C a)

theorem main : Description (Polynomial ℂ) ∧
    ∀ (F : Type) [Field F] [CharZero F], Description F := by sorry

end OMA.S_mo_361019_c2
