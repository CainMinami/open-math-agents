-- corrects: mo-276994
import Mathlib

namespace OMA.S_mo_276994_c2

/-! MathOverflow 276994. Uniform bounds for the number of distinct prime
factors and for the sum of those primes minus their number. -/
theorem main : ∀ n : ℕ, 0 < n →
    let k := n.primeFactors.card
    let d := (∑ p ∈ n.primeFactors, p) - k
    2 ^ k ≤ n ∧ k * (k + 1) ≤ 2 * d ∧ d ≤ n - 1 := by sorry

end OMA.S_mo_276994_c2
