-- corrects: mo-180010-c2
import Mathlib

/-!
MathOverflow 180010, both formulas with the hypotheses from the final edit.
https://mathoverflow.net/questions/180010

The answer is negative for both the affine zero locus and its intersection
with the coordinate torus. Each formula concerns a relatively Zariski-open
dense subset of its own domain. For the torus part, the dimension of its
Zariski closure equals its dimension because it is locally closed.

The three quadrics from `mo-180010-c2` give a single counterexample to
both formulas. The affine zero locus and its torus part have dimension
at most three, while the Jacobian rank is at most two on the nonempty
torus part.
-/

namespace OMA.S_mo_180010_c3

open MvPolynomial

def torusPart {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℂ)) : Set (Fin n → ℂ) :=
  {p ∈ zeroLocus ℂ I | ∀ j, p j ≠ 0}

noncomputable def jacobian {m n : ℕ} (f : Fin m → MvPolynomial (Fin n) ℂ)
    (p : Fin n → ℂ) : Matrix (Fin m) (Fin n) ℂ :=
  fun i j => aeval p (pderiv j (f i))

def noLinearProducts {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  ∀ (k : ℕ) (L : Fin k → MvPolynomial (Fin n) ℂ),
    (∀ i, (L i).totalDegree = 1) → (∏ i, L i) ∉ I

def generically {n : ℕ} (S : Set (Fin n → ℂ)) (P : (Fin n → ℂ) → Prop) : Prop :=
  ∃ U : Set (Fin n → ℂ), U ⊆ S ∧ vanishingIdeal ℂ U = vanishingIdeal ℂ S ∧
    (∀ p ∈ U, ∃ g : MvPolynomial (Fin n) ℂ,
      aeval p g ≠ 0 ∧ ∀ q ∈ S, aeval q g ≠ 0 → q ∈ U) ∧ ∀ p ∈ U, P p

def jacobianFormula {m n : ℕ} (f : Fin m → MvPolynomial (Fin n) ℂ)
    (S : Set (Fin n → ℂ)) : Prop :=
  generically S fun p =>
    ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ vanishingIdeal ℂ S) =
      ((n - (jacobian f p).rank : ℕ) : WithBot ℕ∞)

def universallyHolds
    (domain : ∀ n, Ideal (MvPolynomial (Fin n) ℂ) → Set (Fin n → ℂ)) : Prop :=
  ∀ (m n : ℕ) (f : Fin m → MvPolynomial (Fin n) ℂ)
    (I : Ideal (MvPolynomial (Fin n) ℂ)), Ideal.span (Set.range f) = I →
    (∀ i, Irreducible (f i)) → (∃ d : ℕ, ∀ i, (f i).IsHomogeneous d) →
    noLinearProducts I → (domain n I).Nonempty → jacobianFormula f (domain n I)

theorem main :
    (¬ universallyHolds (fun _ I => zeroLocus ℂ I)) ∧
    (¬ universallyHolds (fun _ I => torusPart I)) := by sorry

end OMA.S_mo_180010_c3
