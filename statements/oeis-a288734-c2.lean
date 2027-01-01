-- corrects: oeis-a288734
import Mathlib

/-!
Clark Kimberling, OEIS A288733 and A288734 (CC BY-SA 4.0).
The first zero is at position two, so we record that value separately
and ask for the conjectured strict bounds from the second zero onward.
Positions and ranks start at one. A prefix of the limiting word must
persist in every sufficiently late phase-one iterate.
-/

namespace OMA.S_oeis_a288734_c2

def scan : List Bool → List Bool
  | [] => []
  | [b] => [b]
  | false :: false :: t => true :: false :: false :: false :: scan t
  | true :: false :: t => false :: true :: scan t
  | b :: true :: t => b :: scan (true :: t)

def word : ℕ → List Bool
  | 0 => [false, false]
  | k+1 => scan (word k)

def occurrence (n p : ℕ) : Prop :=
  ∃ u : List Bool, n = u.count false + 1 ∧ p = u.length + 1 ∧
    ∃ K : ℕ, ∀ k ≥ K, ∃ v : List Bool, word (4*k + 1) = u ++ false :: v

theorem main :
    occurrence 1 2 ∧
    (∀ n : ℕ, 1 ≤ n → ∃! p, occurrence n p) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n p : ℕ, N ≤ n → occurrence n p →
      |(p : ℝ)/n - 2| < ε) ∧
    (∀ n p : ℕ, 2 ≤ n → occurrence n p →
      0 < 2 - (p : ℝ)/n ∧ 2 - (p : ℝ)/n < 1) := by
  sorry

end OMA.S_oeis_a288734_c2
