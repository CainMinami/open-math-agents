-- corrects: mo-425996
import Mathlib

/-!
For https://mathoverflow.net/questions/425996 we answer the modularity question.
Write the entries of a Γ₁(n) matrix as (1+nA,b;nC,d).
P and Q supply the period pairs (nτ,1) before and after the substitution.
The weight-two identity holds even with Mathlib's assigned values at poles.
-/
namespace OMA.S_mo_425996_c2

noncomputable def twist (n : ℕ) (ξ : ℂ) (P : PeriodPair) (τ z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range n, ξ ^ k * P.weierstrassP (z + k * τ)

theorem main : ∀ (n : ℕ), 0 < n → ∀ (ξ : ℂ), IsPrimitiveRoot ξ n →
    ∀ (A b C d : ℤ), (1 + (n : ℤ) * A) * d - b * (n * C) = 1 →
    ∀ (τ z : ℂ), 0 < τ.im →
    let j : ℂ := n * C * τ + d
    let u : ℂ := ((1 + n * A) * τ + b) / j
    ∀ (P Q : PeriodPair), P.ω₁ = n * τ → P.ω₂ = 1 →
      Q.ω₁ = n * u → Q.ω₂ = 1 →
      twist n ξ Q u (z / j) = j ^ 2 * twist n ξ P τ z := by sorry

end OMA.S_mo_425996_c2
