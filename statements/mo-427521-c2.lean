-- corrects: mo-427521
import Mathlib

/-!
Properties of infinite matrices of the form A = (∫_0^1 f(x)(x+k)^n dx)_{k,n}, https://mathoverflow.net/questions/427521
Credit: @pankajarm
Background result: the structure of the matrix. For every `f` integrable on `[0,1]`, with `A k n = ∫ f(x)(x+k)^n`
and moments `μ i = ∫ f(x) x^i` over `[0,1]`: (1) each row is the previous row times the transposed Pascal matrix,
`A (k+1) n = ∑_{i ≤ n} C(n,i) A k i`; (2) `A k n = ∑_{i ≤ n} C(n,i) k^(n-i) μ i`, i.e. `A` factors as the
Vandermonde matrix `(k^j)` times a triangular matrix built from the moments of `f`. The literature question
(where such matrices are studied) is not covered.
-/

namespace OMA.S_mo_427521_c2

open MeasureTheory Set

noncomputable def A (f : ℝ → ℝ) (k n : ℕ) : ℝ := ∫ x in Icc (0 : ℝ) 1, f x * (x + (k : ℝ)) ^ n

noncomputable def μ (f : ℝ → ℝ) (i : ℕ) : ℝ := ∫ x in Icc (0 : ℝ) 1, f x * x ^ i

theorem main : ∀ (f : ℝ → ℝ), IntegrableOn f (Icc (0 : ℝ) 1) →
    (∀ k n : ℕ, A f (k + 1) n = ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * A f k i) ∧
    (∀ k n : ℕ, A f k n =
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (k : ℝ) ^ (n - i) * μ f i) := by
  sorry

end OMA.S_mo_427521_c2
