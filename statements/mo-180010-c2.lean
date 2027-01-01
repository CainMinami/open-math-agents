-- corrects: mo-180010
import Mathlib

/-!
MathOverflow 180010, question 2 with both edits.
https://mathoverflow.net/questions/180010

We ask for even one point of the nonempty torus part where the formula
holds. Failure everywhere also rules out generic validity. Homogeneous
generators of common degree make the ideal homogeneous. Products allow
repeated linear factors, including affine linear polynomials.
-/

namespace OMA.S_mo_180010_c2

open MvPolynomial

def torusPart {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℂ)) : Set (Fin n → ℂ) :=
  {p ∈ zeroLocus ℂ I | ∀ j, p j ≠ 0}

noncomputable def jacobian {m n : ℕ} (f : Fin m → MvPolynomial (Fin n) ℂ)
    (p : Fin n → ℂ) : Matrix (Fin m) (Fin n) ℂ :=
  fun i j => aeval p (pderiv j (f i))

def noLinearProducts {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  ∀ (k : ℕ) (L : Fin k → MvPolynomial (Fin n) ℂ),
    (∀ i, (L i).totalDegree = 1) → (∏ i, L i) ∉ I

theorem main : ∀ (m n : ℕ) (f : Fin m → MvPolynomial (Fin n) ℂ)
    (I : Ideal (MvPolynomial (Fin n) ℂ)), Ideal.span (Set.range f) = I →
    (∀ i, Irreducible (f i)) → (∃ d : ℕ, ∀ i, (f i).IsHomogeneous d) →
    noLinearProducts I → (torusPart I).Nonempty →
    ∃ p ∈ torusPart I,
      ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ vanishingIdeal ℂ (torusPart I)) =
        ((n - (jacobian f p).rank : ℕ) : WithBot ℕ∞) := by sorry

end OMA.S_mo_180010_c2
