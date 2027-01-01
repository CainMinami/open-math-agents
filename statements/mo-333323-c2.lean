-- corrects: mo-333323
import Mathlib

/-!
# Differential criterion for regular sequences (MathOverflow 333323)

At the origin the Hasse derivative indexed by α is the Taylor coefficient
[ X^α ] f, equivalently ∂^α f(0) / α! over ℂ. Pair this jet with an arbitrary
array of weights. Each row of the linear systems below has finite support.
For a prefix, impose homogeneous rows from all products of its entries with
elements of R. For the next entry t, the rows from t * r must interpolate
every admissible right hand side on r. The final system must admit a weight
detecting 1. This is an infinite linear criterion in general, with no claim
of a uniform finite stopping bound for arbitrary subalgebras.
-/

namespace OMA.S_mo_333323_c2

open MvPolynomial

abbrev Weights (n : ℕ) := (Fin n →₀ ℕ) → ℂ

variable {n : ℕ} {R : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)}

noncomputable def jet (w : Weights n) (f : MvPolynomial (Fin n) ℂ) : ℂ :=
  ∑ α ∈ f.support, coeff α f * w α

def compatible (s : List R) (w : Weights n) : Prop :=
  ∀ a ∈ s, ∀ r : R, jet w (↑(a * r)) = 0

def jetTest (s : List R) : Prop :=
  (∃ w : Weights n, compatible s w ∧ jet w 1 ≠ 0) ∧
  ∀ (i : ℕ) (hi : i < s.length), ∀ w : Weights n, compatible (s.take i) w →
    ∃ v : Weights n, compatible (s.take i) v ∧
      ∀ r : R, jet v (↑(s[i] * r)) = jet w (↑r)

theorem main :
    ∀ (n : ℕ) (R : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)) (s : List R),
      RingTheory.Sequence.IsRegular R s ↔ jetTest s := by sorry

end OMA.S_mo_333323_c2
