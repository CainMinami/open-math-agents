-- corrects: mo-404475-c2
import Mathlib

/-!
Growth rate of quadratic exponential sums with monomial coefficients,
https://mathoverflow.net/questions/404475

For `d : ℕ` and even `M > 0`, define
`S d M = ∑_{n=1}^{M} n^d e(n^2 / (2M))`, where `e(x) = exp(2πix)`.
The definition of `S` and the reflection identity come from `mo-404475-c2`.

`mo-404475-c2` established only an algebraic reflection identity and its `d = 1` consequence
`2 S 1 M = M (S 0 M + 1)`, without evaluating `S 0 M` or determining the asymptotic growth
rate of `S d M` as even `M → ∞`.

`mo-404475-c3` states the full asymptotic answer for all `d : ℕ`:
1. For `d = 0` and every even `M > 0`, `S 0 M = exp (π * I / 4) * √M` exactly.
2. For every `d ≥ 1`, as even `M = 2k → ∞`,
   `S d (2k) / (2k) ^ (d + 1/2) → (1 / 2) * exp (π * I / 4)`.
-/

namespace OMA.S_mo_404475_c3

open Complex Filter
open scoped Topology

/-- `S_d(M) = ∑_{n=1}^M n^d e(n^2/(2M))` where `e(x) = exp(2πix)`. -/
noncomputable def S (d M : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ d * exp (2 * Real.pi * I * ((n : ℂ) ^ 2 / (2 * (M : ℂ))))

theorem main :
    (∀ M : ℕ, 0 < M → Even M →
      S 0 M = exp (Real.pi * I / 4) * (Real.sqrt M : ℂ)) ∧
    (∀ d : ℕ, 1 ≤ d →
      Tendsto
        (fun k : ℕ => S d (2 * k) / (((2 * k : ℝ) ^ ((d : ℝ) + 1 / 2) : ℝ) : ℂ))
        atTop (𝓝 ((1 / 2 : ℂ) * exp (Real.pi * I / 4)))) := by sorry

end OMA.S_mo_404475_c3
