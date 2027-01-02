-- corrects: mo-58182
import Mathlib

/-!
Computing exponential sums rapidly?, https://mathoverflow.net/questions/58182
Credit: @pankajarm
Partial answer for rational phases. With `e(x) = exp(2πix)`: for `P ∈ ℤ[x]` and `q ≥ 1`, the sum of
`e(P(n)/q)` over `N ≤ n < N + kq` equals `k` times the complete sum over `0 ≤ r < q`, so it costs `q` terms
however large `N` and `M = kq` are; and (the quadratic Gauss-sum case the question mentions) for odd `q` and
`gcd(a,q) = 1`, `|∑_{r<q} e(a r²/q)|² = q`. Polynomials with irrational coefficients, lengths not a multiple
of `q`, and any running-time bound for degree > 2 are not covered.
-/

namespace OMA.S_mo_58182_c2
open Complex

theorem main :
    (∀ (P : Polynomial ℤ) (q N k : ℕ), 0 < q →
      ∑ n ∈ Finset.Ico N (N + k * q),
          exp (2 * Real.pi * I * ((P.eval (n : ℤ) : ℤ) : ℂ) / q) =
        k * ∑ r ∈ Finset.range q, exp (2 * Real.pi * I * ((P.eval (r : ℤ) : ℤ) : ℂ) / q)) ∧
    (∀ (a : ℤ) (q : ℕ), Odd q → Int.gcd a q = 1 →
      ‖∑ r ∈ Finset.range q, exp (2 * Real.pi * I * ((a * (r : ℤ) ^ 2 : ℤ) : ℂ) / q)‖ ^ 2 = q) := by
  sorry

end OMA.S_mo_58182_c2
