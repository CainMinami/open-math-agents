-- corrects: mo-374371
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Self-duality of elementary symmetric cones

Source: Denis Serre, https://mathoverflow.net/questions/374371
Credit: @yxchen-leo

The first edition states the introductory observation about the positive orthant
when k = n, using elementary symmetric functions of the multiset of coordinates.
This edition retains that convention and asks Serre's question for every n ≥ 3
and 2 ≤ k ≤ n. The parameter may depend on both indices. The displayed form
is symmetric and bilinear by its formula, so positive definiteness is the
remaining condition for a scalar product. Self-duality means equality with the
set of all vectors pairing nonnegatively with the entire cone.

The numerical guess at the end of the post is not a restriction on the parameter.
-/

namespace OMA.S_mo_374371_c2

/-- The first k elementary symmetric polynomials are nonnegative. -/
def cone {n : ℕ} (k : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ j : ℕ, 1 ≤ j → j ≤ k → 0 ≤ (Finset.univ.val.map x).esymm j}

/-- The one-parameter family in the question. -/
noncomputable def form {n : ℕ} (α : ℝ) (x y : Fin n → ℝ) : ℝ :=
  (∑ i, x i * y i) + α * (∑ i, x i) * (∑ i, y i)

def dual {n : ℕ} (α : ℝ) (K : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {y | ∀ x ∈ K, form α x y ≥ 0}

theorem main :
    ∀ n : ℕ, 3 ≤ n → ∀ k : ℕ, 2 ≤ k → k ≤ n →
      ∃ α : ℝ, (∀ x : Fin n → ℝ, x ≠ 0 → 0 < form α x x) ∧
        @cone n k = dual α (cone k) := by
  sorry

end OMA.S_mo_374371_c2
