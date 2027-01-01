-- corrects: oeis-a288740
import Mathlib

/-!
Clark Kimberling, OEIS A288740 and A288736 (CC BY-SA 4.0).
https://oeis.org/A288740
Adapted from @jatin6. The strict bounds in the conjecture have two
endpoint exceptions. We specify both exactly and retain the full limit.
Positions and ranks are one-based in the phase-two limiting word.
-/
namespace OMA.S_oeis_a288740_c2

def scan : List Bool → List Bool
  | [] => []
  | [b] => [b]
  | false :: false :: t => true :: false :: false :: false :: scan t
  | true :: false :: t => false :: true :: scan t
  | b :: true :: t => b :: scan (true :: t)

def word : ℕ → List Bool
  | 0 => [false,false]
  | k+1 => scan (word k)

def hit (w : List Bool) (n p : ℕ) : Prop :=
  ∃ u v : List Bool, w = u ++ true :: v ∧ n = u.count true + 1 ∧ p = u.length + 1

def occurrence (n p : ℕ) : Prop := ∃ k : ℕ, hit (word (4*k + 2)) n p

theorem main :
    (∀ n : ℕ, 1 ≤ n → ∃! p, occurrence n p) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n p : ℕ, N ≤ n → occurrence n p →
      |(p:ℝ)/n - 2| < ε) ∧
    (∀ n p : ℕ, occurrence n p →
      -(2/3) ≤ 2 - (p:ℝ)/n ∧ 2 - (p:ℝ)/n ≤ 1/2 ∧
      (2 - (p:ℝ)/n = -(2/3) ↔ n = 3) ∧ (2 - (p:ℝ)/n = 1/2 ↔ n = 2)) := by sorry

end OMA.S_oeis_a288740_c2
