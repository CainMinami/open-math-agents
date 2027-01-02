-- corrects: mo-306305
import Mathlib

namespace OMA.S_mo_306305_c2

/-!
An answer by examples to https://mathoverflow.net/questions/306305.

See A. V. Geramita, B. Harbourne and J. Migliore, *Star configurations in P^n*,
https://arxiv.org/abs/1203.5685, Proposition 2.9(2). For points cut out by
pairs of m lines in the plane with no triple intersection, the h-vector
is (1, 2, ..., m - 1). Thus their Hilbert function reaches the number of
points at degree m - 2. Here we exhibit such configurations explicitly
and prove their exact normality threshold over any field.

Take the lines t² X - t Y + Z = 0 for t in T. The intersection indexed by
{a,b} has coordinates [1 : a+b : ab]. The first coordinate trivializes
O(d) on this reduced point set, so restriction of global sections is
evaluation of degree-d homogeneous forms in the displayed coordinates.
-/

/-- The normalized representative of the intersection indexed by a pair. -/
def point {K : Type} [Field K] (s : Finset K) : Fin 3 → K :=
  ![1, ∑ a ∈ s, a, ∏ a ∈ s, a]

/-- For m ≥ 3 the family has binomial(m,2) distinct projective points.
Its first normal degree is m - 2, strictly below the point count minus one. -/
theorem main : ∀ (K : Type) [Field K] (T : Finset K), 3 ≤ T.card →
    let I := T.powersetCard 2
    I.card = T.card.choose 2 ∧
    T.card - 2 < I.card - 1 ∧
    (∀ i : ↥I, point i.val ≠ 0) ∧
    (∀ i j : ↥I, i ≠ j → ∀ c : K, point i.val ≠ c • point j.val) ∧
    ∀ d : ℕ, (∀ v : ↥I → K, ∃ f : MvPolynomial (Fin 3) K,
      f.IsHomogeneous d ∧ ∀ i : ↥I, MvPolynomial.eval (point i.val) f = v i) ↔
      T.card - 2 ≤ d := by
  sorry

end OMA.S_mo_306305_c2
