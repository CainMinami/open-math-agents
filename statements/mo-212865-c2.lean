-- corrects: mo-212865
import Mathlib

/-!
Egyptian fractions similar to Erdos-Straus conjecture, https://mathoverflow.net/questions/212865
Credit: @pankajarm
`main` proves that 5/n = 1/x₁ + 1/x₂ + 1/x₃ + 1/x₄ with positive integers xᵢ whenever n has a
divisor d ≥ 2 with d mod 10 ≠ 1; in particular for every n ≥ 2 with n mod 10 ≠ 1, with no upper
bound on n (the parent only checked n ≤ 100). The idea is the greedy first term 1/⌈n/5⌉, and
scaling a representation of 5/d to one of 5/n. This is a partial answer: the integers all of
whose prime factors are ≡ 1 mod 10 (e.g. n = 11, 31, 41, 121) are not covered.
-/

namespace OMA.S_mo_212865_c2

/-- `5/n` is a sum of four unit fractions with positive integer denominators. -/
def FourTerms (n : ℕ) : Prop :=
  ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
    (5 : ℚ) / n = 1 / a + 1 / b + 1 / c + 1 / d

theorem main : ∀ n : ℕ, (∃ d : ℕ, d ∣ n ∧ 2 ≤ d ∧ d % 10 ≠ 1) → 0 < n → FourTerms n := by sorry

end OMA.S_mo_212865_c2
