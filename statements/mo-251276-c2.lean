-- corrects: mo-251276
import Mathlib

/-!
Rationality of the sum of the reciprocals of the values of a polynomial, https://mathoverflow.net/questions/251276
Credit: @pankajarm
A sufficient criterion for rationality (classical telescoping): for `f(n) = (n + a)(n + a + k)` with
integers `a ≥ 0`, `k ≥ 1`, `S(f) = ∑_{n ≥ 1} 1/f(n)` equals the rational number
`(1/k) ∑_{j=0}^{k-1} 1/(a + j + 1)`; `a = 0, k = 1` is the asker's `S(n² + n) = 1`.
This is a partial answer: it gives one family of rational cases; decidability in general is not covered.
The parent only checked the two listed examples `ζ(2) = π²/6` and `S(n² + n) = 1`.
-/

namespace OMA.S_mo_251276_c2

theorem main : ∀ (a k : ℕ), 0 < k →
    HasSum (fun n : ℕ => 1 / (((n : ℝ) + 1 + a) * ((n : ℝ) + 1 + a + k)))
      (((∑ j ∈ Finset.range k, (1 : ℚ) / ((a : ℚ) + j + 1)) / k : ℚ) : ℝ) := by sorry

end OMA.S_mo_251276_c2
