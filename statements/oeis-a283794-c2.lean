-- corrects: oeis-a283794
import Mathlib

/-!
Positions of ones in the limiting word of https://oeis.org/A288375.
Source https://oeis.org/A283794 (OEIS, CC BY-SA 4.0).

Each pass scans disjoint pairs 00 and 10 from the left, copying unmatched
bits. Both ranks and positions start at one. The original strict bounds
have two equality cases, at ranks 1 and 4. We specify both values and
retain each strict inequality at every other rank.
-/

namespace OMA.S_oeis_a283794_c2

open Filter Topology

def step : List Bool → List Bool
  | b :: false :: xs => true :: false :: false :: b :: step xs
  | b :: xs => b :: step xs
  | [] => []

def word : ℕ → List Bool
  | 0 => [false, false]
  | t + 1 => step (word t)

/-- Scan from position p for the one with zero-based rank i. -/
def locate : List Bool → ℕ → ℕ → Option ℕ
  | [], _, _ => none
  | false :: xs, p, i => locate xs (p + 1) i
  | true :: _, p, 0 => some p
  | true :: xs, p, i + 1 => locate xs (p + 1) i

def isPosition (n p : ℕ) : Prop :=
  ∀ᶠ t : ℕ in atTop, locate (word t) 1 (n - 1) = some p

theorem main : ∃ a : ℕ → ℕ,
    (∀ n, 1 ≤ n → isPosition n (a n)) ∧
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 2) ∧
    a 1 = 1 ∧ a 4 = 9 ∧
    (∀ n : ℕ, 1 ≤ n → n ≠ 4 → -(1 / 4 : ℝ) < 2 - (a n : ℝ) / n) ∧
    (∀ n : ℕ, 2 ≤ n → 2 - (a n : ℝ) / n < 1) := by sorry

end OMA.S_oeis_a283794_c2
