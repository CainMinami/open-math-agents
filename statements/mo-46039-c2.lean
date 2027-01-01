-- corrects: mo-46039
import Mathlib

/-!
# Product principal polarization on E × E (MO 46039)
https://mathoverflow.net/questions/46039

We work in the endomorphism coordinates of the question. For E over F₅
given by y² = x³ - x, the Gaussian generator acts by (x,y) ↦ (-x,2y).
The origin polarization on E identifies the dual of i with its inverse
(since i fixes the origin), hence duality on ℤ[i] is conjugation.
The divisor E × 0 + 0 × E gives the direct sum of these identifications.
Thus its matrix is I and its pullback by M is Mᴴ I M, as in the
Rosati description in the source comments. We allow all endomorphism
matrices since Mᴴ M = I already implies invertibility.
-/

namespace OMA.S_mo_46039_c2

abbrev Mat := Matrix (Fin 2) (Fin 2) GaussianInt

def preserves (M : Mat) : Prop := M.conjTranspose * M = 1

def phase : Fin 4 → GaussianInt := ![1, -1, ⟨0, 1⟩, ⟨0, -1⟩]

def monomial (p : Bool × Fin 4 × Fin 4) : Mat :=
  if p.1 then !![0, phase p.2.1; phase p.2.2, 0]
  else !![phase p.2.1, 0; 0, phase p.2.2]

theorem main :
    (∀ M : Mat, preserves M ↔ ∃ p, M = monomial p) ∧
    Nat.card {M : Mat // preserves M} = 32 := by sorry

end OMA.S_mo_46039_c2
