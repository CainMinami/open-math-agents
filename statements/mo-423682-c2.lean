-- corrects: mo-423682
import Mathlib

/-!
A not-quadratic sieve? (Or: Selberg and the like, without a square), https://mathoverflow.net/questions/423682
Credit: @pankajarm
With `λ_d = μ(d) log(D/d) / log D` for `d ≤ D` (else `0`), `Θ n = ∑_{d ∣ n} λ_d` and `S₁ = ∑_{n ≤ N} |Θ n|`, this
proves `Θ 1 = 1`, `Θ p = log p / log D` for primes `p ≤ D`, `Θ n = 1` when every prime factor of `n` exceeds `D`,
and hence `S₁ ≥ #{n ≤ N : every prime factor of n exceeds D}`. This is a partial answer: with the standard count
`≍ N / log D` of such `n` for `N ≥ D²` (not formalized here) it shows `O(N / log D)` would be sharp; the upper bound
itself is not covered.
-/

namespace OMA.S_mo_423682_c2

/-- The smoothed Selberg weight. -/
noncomputable def lam (D d : ℕ) : ℝ :=
  if d ≤ D then (ArithmeticFunction.moebius d : ℝ) * Real.log ((D : ℝ) / d) / Real.log D else 0

/-- `Θ n = ∑_{d ∣ n} λ_d`. -/
noncomputable def Θ (D n : ℕ) : ℝ := ∑ d ∈ n.divisors, lam D d

/-- `S₁ = ∑_{1 ≤ n ≤ N} |Θ n|`. -/
noncomputable def S1 (N D : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 N, |Θ D n|

theorem main : ∀ N D : ℕ, 2 ≤ D →
    Θ D 1 = 1 ∧
    (∀ p : ℕ, p.Prime → p ≤ D → Θ D p = Real.log p / Real.log D) ∧
    (∀ n : ℕ, 1 ≤ n → (∀ p ∈ n.primeFactors, D < p) → Θ D n = 1) ∧
    ((((Finset.Icc 1 N).filter fun n => ∀ p ∈ n.primeFactors, D < p).card : ℝ) ≤ S1 N D) := by
  sorry

end OMA.S_mo_423682_c2
