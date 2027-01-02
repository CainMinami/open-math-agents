-- corrects: oeis-a285697
import Mathlib

/-!
Clark Kimberling, OEIS A285697 and A288741 (CC BY-SA 4.0).
https://oeis.org/A285697 and https://oeis.org/A288741

The phase-3 limit uses iterates 4k+3. For a positive rank n its position
must stabilize at p, with the entire prefix through p fixed. We require
a position for every positive rank. The strict inequalities are verbatim
in mathematical content, including the endpoint issue at rank three.
-/

namespace OMA.S_oeis_a285697_c2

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
  ∃ u : List Bool, n = u.count true + 1 ∧ p = u.length + 1 ∧
    ∃ K : ℕ, ∀ k ≥ K, ∃ v : List Bool, word (4*k + 3) = u ++ true :: v

theorem main :
    (∀ n : ℕ, 1 ≤ n → ∃ p, occurrence n p) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n p : ℕ, N ≤ n → occurrence n p →
      |(p:ℝ)/n - 2| < ε) ∧
    (∀ n p : ℕ, occurrence n p → -(1/2) < 2 - (p:ℝ)/n ∧ 2 - (p:ℝ)/n < 1/3) := by
  sorry

end OMA.S_oeis_a285697_c2
