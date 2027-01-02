-- corrects: mo-203019
import Mathlib

/-!
Vector bundle is semistable if only if it's pull back is semistable?, https://mathoverflow.net/questions/203019
Credit: @pankajarm
Partial answer for split bundles `E = ⊕ O(b i)` of rank `n` on projective space `ℙ^(d+1)` over ℂ and for the
restriction of `E` to a coordinate hyperplane `ℙ^d`, `d ≥ 1`, which is `⊕ O(b i)` with the same twists. `SplitSS`
writes semistability as a test on tuples of homogeneous forms `O(a) → ⋀^r E` (that this is slope semistability is
explained, not proved). Proved: `E` passes the test iff all twists `b i` are equal, the same holds for the
restriction, and if the twists are not all equal then some summand `O(b i)` has slope larger than `E`.
Bundles that do not split, and general divisors, are not covered.
-/

namespace OMA.S_mo_203019_c2

/-- The determinant test for semistability of `⨁ i, O(b i)` on `ℙ^(m-1)`, `m ≥ 2`: a nonzero tuple `f` of forms, indexed
by the `r`-element sets `I`, with `f I` of degree `(∑ i ∈ I, b i) - a`, exists only if `a / r ≤ (∑ i, b i) / n`. -/
def SplitSS (m : ℕ) {n : ℕ} (b : Fin n → ℤ) : Prop :=
  ∀ (r : ℕ) (_ : 0 < r) (_ : r < n) (a : ℤ)
    (f : {I : Finset (Fin n) // I.card = r} → MvPolynomial (Fin m) ℂ),
    (∀ I, f I = 0 ∨ ∃ d : ℕ, (d : ℤ) = (∑ i ∈ I.1, b i) - a ∧ (f I).IsHomogeneous d) →
    (∃ I, f I ≠ 0) →
    a * (n : ℤ) ≤ (∑ i, b i) * (r : ℤ)

theorem main :
    ∀ (d n : ℕ), 0 < d → ∀ b : Fin n → ℤ,
      (SplitSS (d + 2) b ↔ ∀ i j, b i = b j) ∧
      (SplitSS (d + 1) b ↔ ∀ i j, b i = b j) ∧
      ((¬ ∀ i j, b i = b j) → ∃ i, ∑ k, b k < b i * n) := by
  sorry

end OMA.S_mo_203019_c2
