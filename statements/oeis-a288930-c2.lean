-- corrects: oeis-a288930
import Mathlib

/-!
Clark Kimberling, OEIS A288930 (https://oeis.org/A288930).
Use the corrected A288929 rule 10 → 10011, consistent with its displayed
iterates and the positions 2, 3, 6, 9, 10, 15, 16, 19, ... . The old code
under A288930 instead prints 1 → 10011.
Since consecutive words need not be nested, specify each position by
eventual agreement of the finite iterates. Both ranks and positions start at 1.
The entry leaves m undefined. We ask whether any single real m works
alongside the stated limit, including the possible choice m = 3.
-/

namespace OMA.S_oeis_a288930_c2

open Filter Topology

def step : List ℕ → List ℕ
  | 0 :: 0 :: l => 1 :: 0 :: 0 :: 0 :: step l
  | 1 :: 0 :: l => 1 :: 0 :: 0 :: 1 :: 1 :: step l
  | x :: l => x :: step l
  | [] => []

def iter : ℕ → List ℕ
  | 0 => [0, 0]
  | k + 1 => step (iter k)

def positionsFrom (p : ℕ) : List ℕ → List ℕ
  | [] => []
  | 0 :: l => p :: positionsFrom (p + 1) l
  | _ :: l => positionsFrom (p + 1) l

def positions := positionsFrom 1

def IsA288930 (a : ℕ → ℕ) : Prop :=
  ∀ i : ℕ, ∀ᶠ k in atTop, (positions (iter k))[i]? = some (a (i + 1))

theorem main : ∃ a : ℕ → ℕ, IsA288930 a ∧
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 3) ∧
    ∃ m : ℝ, ∀ n : ℕ, 1 ≤ n →
      0 < m - (a n : ℝ) / n ∧ m - (a n : ℝ) / n < 3 / 2 := by sorry

end OMA.S_oeis_a288930_c2
