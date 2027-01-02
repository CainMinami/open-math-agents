-- corrects: mo-429681
import Mathlib

/-!
Naive construction of modular forms of rational weights, https://mathoverflow.net/questions/429681
Credit: @pankajarm
Background result on the denominators: if `f = ∑ aₙ qⁿ` has integer coefficients, `a₀ = 1` and
`aₙ` even for `n ≥ 1` (as for `θ = 1 + 2q + 2q⁴ + ⋯`), then `f` has a formal square root
`g = ∑ gₙ qⁿ` over `ℚ` with `g₀ = 1`, and every such `g` has `2ⁿ⁻¹ gₙ ∈ ℤ` for `n ≥ 1`. So the
denominators of the asker's `bₙ` divide `2ⁿ⁻¹`. Squares are coefficientwise Cauchy products.
Modularity of `θ^{1/2}` (the question) is not covered.
-/

namespace OMA.S_mo_429681_c2

/-- `g` is a formal square root of `∑ aₙ qⁿ` with constant term `1`. -/
def IsSqrt (a : ℕ → ℤ) (g : ℕ → ℚ) : Prop :=
  g 0 = 1 ∧ ∀ n, ∑ i ∈ Finset.range (n + 1), g i * g (n - i) = a n

theorem main : ∀ a : ℕ → ℤ, a 0 = 1 → (∀ n, 0 < n → Even (a n)) →
    (∃ g, IsSqrt a g) ∧
    ∀ g, IsSqrt a g → ∀ n, 0 < n → ∃ k : ℤ, (2 : ℚ) ^ (n - 1) * g n = k := by sorry

end OMA.S_mo_429681_c2
