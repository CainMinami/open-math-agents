-- corrects: mo-447455
import Mathlib

/-!
On H. Cohen's four continued fractions for zeta(3), zeta(5), zeta(7), https://mathoverflow.net/questions/447455
Credit: @pankajarm
Background result on the question's other displayed claims (the parent only checks the three quintic
recurrences): (1) the degree-7 recurrence with `u 0 = 1` (its `n = 0` case forces `u 1 = 5 u 0`) has the unique
solution `u n = (n+1)^2 + n^2`, i.e. `delta(n+1)`; (2) the factorial variant `a(n) = (n^2-n+1)(n-1)!` obeys
`(n+1)^4 a_{n+1} = (2n+1)(n^4+2n^3+10n^2+9n+3) a_n - n^6 a_{n-1}` (indexing `u m = a(m+1)`); (3) the sum-of-powers
forms of Apery's cubic and of `A, B, C, D` (with `lambda = 1/2 ± sqrt(1/6)`, `psi = 1/2 ± sqrt(1/12)`).
This is background, not an answer: whether further quintic solutions exist (the actual question) is not covered.
-/

namespace OMA.S_mo_447455_c2

/-- The sextic of the degree-7 recurrence. -/
def Q7 (n : ℚ) : ℚ := n ^ 6 + 3 * n ^ 5 + 17 * n ^ 4 + 29 * n ^ 3 + 35 * n ^ 2 + 21 * n + 5

/-- The factorial sequence `u m = a(m+1) = (m^2+m+1) m!`. -/
def fa (m : ℕ) : ℚ := ((m : ℚ) ^ 2 + m + 1) * (m.factorial : ℚ)

theorem main :
    (∀ u : ℕ → ℚ, u 0 = 1 → u 1 = 5 * u 0 →
      (∀ n : ℕ, ((n : ℚ) + 2) ^ 7 * u (n + 2) =
        (2 * ((n : ℚ) + 1) + 1) * Q7 ((n : ℚ) + 1) * u (n + 1) - ((n : ℚ) + 1) ^ 7 * u n) →
      ∀ n : ℕ, u n = ((n : ℚ) + 1) ^ 2 + (n : ℚ) ^ 2) ∧
    (∀ n : ℕ, ((n : ℚ) + 2) ^ 4 * fa (n + 2) =
      (2 * ((n : ℚ) + 1) + 1) * (((n : ℚ) + 1) ^ 4 + 2 * ((n : ℚ) + 1) ^ 3 + 10 * ((n : ℚ) + 1) ^ 2
        + 9 * ((n : ℚ) + 1) + 3) * fa (n + 1) - ((n : ℚ) + 1) ^ 6 * fa n) ∧
    (∀ x : ℝ,
      (2 * x + 1) * (17 * x ^ 2 + 17 * x + 5) = x ^ 3 + (x + 1) ^ 3 + 4 * (2 * x + 1) ^ 3 ∧
      (2 * x + 1) * (x ^ 4 + 2 * x ^ 3 + 10 * x ^ 2 + 9 * x + 3) =
        x ^ 5 + (x + 1) ^ 5 + 6 * (x + 1 / 3) ^ 3 + 6 * (x + 2 / 3) ^ 3 ∧
      (2 * x + 1) * (x ^ 4 + 2 * x ^ 3 + 10 * x ^ 2 + 9 * x + 7) =
        x ^ 5 + (x + 1) ^ 5 + 6 * x ^ 3 + 6 * (x + 1) ^ 3 ∧
      (2 * x + 1) * (x ^ 4 + 2 * x ^ 3 + 20 * x ^ 2 + 19 * x + 13) =
        x ^ 5 + (x + 1) ^ 5 + 16 * (x + (1 / 2 + Real.sqrt (1 / 6))) ^ 3
          + 16 * (x + (1 / 2 - Real.sqrt (1 / 6))) ^ 3 ∧
      (2 * x + 1) * (x ^ 6 + 3 * x ^ 5 + 17 * x ^ 4 + 29 * x ^ 3 + 35 * x ^ 2 + 21 * x + 5) =
        x ^ 7 + (x + 1) ^ 7 + 8 * x ^ 5 + 8 * (x + 1) ^ 5 - 8 * (x + (1 / 2 + Real.sqrt (1 / 12))) ^ 3
          - 8 * (x + (1 / 2 - Real.sqrt (1 / 12))) ^ 3) := by sorry

end OMA.S_mo_447455_c2
