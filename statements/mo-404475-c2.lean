-- corrects: mo-404475
import Mathlib

/-!
Growth rate of quadratic exponential sums with monomial coefficients, https://mathoverflow.net/questions/404475
Credit: @pankajarm
`S d M = ∑_{n=1}^{M} n^d e(n^2/(2M))`, `e(z) = exp(2πiz)`, for even `M > 0`, as in the question.
Partial answer (exact structure, no asymptotics): `main` proves the reflection identity
`S d M = ∑_{k=0}^{M-1} (M-k)^d e(k^2/(2M))` for every `d` (from `e((M-k)^2/(2M)) = e(k^2/(2M))`, `M` even),
and its consequence `2 S 1 M = M (S 0 M + 1)`, so the `d = 1` growth rate reduces exactly to the
quadratic Gauss sum `S 0 M`. The evaluation `S 0 M = e^{πi/4} √M` and the asymptotics for `d ≥ 2`
are not covered. Idea: the reflection / summation-by-parts hint in Conrad's comment.
The parent only computed the single value `M = 2`.
-/

namespace OMA.S_mo_404475_c2

open Complex

/-- `S_d(M) = ∑_{n=1}^M n^d e(n^2/(2M))`. -/
noncomputable def S (d M : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ d * exp (2 * Real.pi * I * ((n : ℂ) ^ 2 / (2 * M)))

theorem main : ∀ M : ℕ, 0 < M → Even M →
    (∀ d : ℕ, S d M = ∑ k ∈ Finset.range M,
        ((M : ℂ) - k) ^ d * exp (2 * Real.pi * I * ((k : ℂ) ^ 2 / (2 * M)))) ∧
    2 * S 1 M = (M : ℂ) * (S 0 M + 1) := by sorry

end OMA.S_mo_404475_c2
