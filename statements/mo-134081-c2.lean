-- corrects: mo-134081
import Mathlib

/-!
Would the following conjectures imply Cramer's conjecture?, https://mathoverflow.net/questions/134081
Credit: @pankajarm
Background result on the question's claim that the twin prime conjecture gives `σ₋ = 0`. Definitions of
`r₀, k₀, ρ, σ` follow the question (in Lean, `log 0 = 0` and `x / 0 = 0`). Proved: (1) if `p ≥ 3` and `p + 2`
are prime then `r₀(p+1) = 1`, `k₀(p+1) = 1`, `ρ(p+1) = 2`; (2) if there are infinitely many twin primes, then
for every `ε > 0` there are arbitrarily large composite `n` with `0 < σ(n) < ε`. Not covered: the main
question (whether the density conjectures and twin primes imply Cramér's conjecture).
-/

namespace OMA.S_mo_134081_c2

open Filter

/-- The twin prime conjecture. -/
def TwinPrimes : Prop := Set.Infinite {p : ℕ | p.Prime ∧ (p + 2).Prime}

/-- Fundamental primality radius `r₀(n) = inf {r ≤ n - 2 | n - r and n + r prime}`. -/
noncomputable def r₀ (n : ℕ) : ℕ := sInf {r : ℕ | r ≤ n - 2 ∧ (n - r).Prime ∧ (n + r).Prime}

/-- Order of centrality `k₀(n) = π(n + r₀(n)) - π(n - r₀(n))`. -/
noncomputable def k₀ (n : ℕ) : ℕ := Nat.primeCounting (n + r₀ n) - Nat.primeCounting (n - r₀ n)

/-- `ρ(n) = 2 r₀(n) / k₀(n)`. -/
noncomputable def ρ (n : ℕ) : ℝ := (2 * r₀ n : ℝ) / (k₀ n : ℝ)

/-- `σ(n) = log ρ(n) / log log n`. -/
noncomputable def σ (n : ℕ) : ℝ := Real.log (ρ n) / Real.log (Real.log (n : ℝ))

theorem main :
    (∀ p : ℕ, 3 ≤ p → p.Prime → (p + 2).Prime →
      r₀ (p + 1) = 1 ∧ k₀ (p + 1) = 1 ∧ ρ (p + 1) = 2) ∧
    (TwinPrimes → ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, ¬ n.Prime ∧ 0 < σ n ∧ σ n < ε) := by sorry

end OMA.S_mo_134081_c2
