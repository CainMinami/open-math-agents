-- corrects: mo-210195
import Mathlib

/-!
For the support consisting of two pure powers of degree n+1 and arbitrary
terms of total degree at most d < n, the gap in the support gives a linear
bound in n for fixed d. In particular n = 99 and d = 4 give 792.
The three equations are f = 0, ∂f/∂x = 0 and ∂f/∂y = 0.
-/
namespace OMA.S_mo_210195_c2

def singular (n : ℕ) (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℝ) (p : ℝ × ℝ) : Prop :=
  (p.1 ^ (n+1) + p.2 ^ (n+1) + ∑ k ∈ s, c k * p.1 ^ k.1 * p.2 ^ k.2) = 0 ∧
  ((n+1 : ℝ) * p.1 ^ n + ∑ k ∈ s, c k * k.1 * p.1 ^ (k.1-1) * p.2 ^ k.2) = 0 ∧
  ((n+1 : ℝ) * p.2 ^ n + ∑ k ∈ s, c k * k.2 * p.1 ^ k.1 * p.2 ^ (k.2-1)) = 0

theorem main : ∀ (n d : ℕ), d < n → ∀ (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℝ),
    (∀ k ∈ s, k.1 + k.2 ≤ d) →
    ∀ t : Finset (ℝ × ℝ), (∀ p ∈ t, singular n s c p) →
      t.card ≤ max 1 (2*d*n) := by sorry

end OMA.S_mo_210195_c2
