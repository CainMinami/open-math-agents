-- corrects: arxiv-2006.04927
import Mathlib

/-!
# The amalgamation of two admissible Newton polygons is admissible

Source: https://arxiv.org/abs/2006.04927
Credit: @pankajarm; Oort's conjecture as discussed by Joe Kramer-Miller.

Oort's conjecture asks whether the amalgamation `ξ₁ ⊕ ξ₂` of Newton polygons of curves of
genus `g₁`, `g₂` is the Newton polygon of a curve of genus `g₁ + g₂`. A Newton polygon is modelled
by its multiset of slopes (each with multiplicity), and amalgamation is the sum of multisets.
This is a partial answer: it proves the necessary combinatorial part, namely that the amalgamation
of two admissible polygons (slopes in `[0,1]`, symmetric under `λ ↦ 1 - λ`, integral breakpoints:
`mult(λ) · λ ∈ ℤ`) is admissible, and that every admissible polygon of height `h` ends at
`(h, h/2)`, so `ξ₁ ⊕ ξ₂` has height `2(g₁+g₂)` and endpoint `(2(g₁+g₂), g₁+g₂)`.
Whether `ξ₁ ⊕ ξ₂` occurs for a curve, the conjecture itself, is not covered.
-/

namespace OMA.S_arxiv_2006_04927_c2

/-- A multiset of slopes is an admissible (symmetric, integral) Newton polygon. -/
def Admissible (M : Multiset ℚ) : Prop :=
  (∀ l ∈ M, 0 ≤ l ∧ l ≤ 1) ∧ M.map (fun l => 1 - l) = M ∧
    ∀ l : ℚ, ∃ n : ℤ, (M.count l : ℚ) * l = n

theorem main : ∀ M₁ M₂ : Multiset ℚ, Admissible M₁ → Admissible M₂ →
    Admissible (M₁ + M₂) ∧
    (M₁ + M₂).sum = ((M₁ + M₂).card : ℚ) / 2 ∧
    (∀ g₁ g₂ : ℕ, M₁.card = 2 * g₁ → M₂.card = 2 * g₂ →
      (M₁ + M₂).card = 2 * (g₁ + g₂) ∧ (M₁ + M₂).sum = ((g₁ + g₂ : ℕ) : ℚ)) := by
  sorry

end OMA.S_arxiv_2006_04927_c2
