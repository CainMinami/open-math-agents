-- corrects: oeis-a288737
import Mathlib

/-!
Clark Kimberling, OEIS A288737 and A288736 (CC BY-SA 4.0).
Adapted from @jatin6. Retain the limit and test the strict bounds beyond
the exceptional first term. Positions and ranks are one-based and must
persist in all sufficiently late phase-two iterates.
-/
namespace OMA.S_oeis_a288737_c2

def scan : List Bool → List Bool
  | [] => []
  | [b] => [b]
  | false :: false :: t => true :: false :: false :: false :: scan t
  | true :: false :: t => false :: true :: scan t
  | b :: true :: t => b :: scan (true :: t)

def word : ℕ → List Bool
  | 0 => [false,false]
  | k+1 => scan (word k)

def occurrence (n p : ℕ) : Prop :=
  ∃ K : ℕ, ∀ k ≥ K, ∃ u v : List Bool, word (4*k + 2) = u ++ false :: v ∧
    n = u.count false + 1 ∧ p = u.length + 1

theorem main :
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n p : ℕ, N ≤ n → occurrence n p →
      |(p:ℝ)/n - 2| < ε) ∧
    (∀ n p : ℕ, 2 ≤ n → occurrence n p → 0 < 2 - (p:ℝ)/n ∧ 2 - (p:ℝ)/n < 1) := by
  sorry

end OMA.S_oeis_a288737_c2
