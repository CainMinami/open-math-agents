-- corrects: oeis-a285303
import Mathlib

/-!
OEIS A285303, Clark Kimberling, https://oeis.org/A285303 (CC BY-SA 4.0).
We specify the entire increasing enumeration of the positions of 1 in A284932
by its range. Both positions and ranks start at one. The fixed point is read
by eventual agreement of the iterates at each coordinate. The decimal prefix
and the strict bound are retained exactly as printed. The obstruction to the
conjecture already occurs in the limit, independently of the initial terms.
-/

namespace OMA.S_oeis_a285303_c2

open Filter Topology

def step : List ℕ → List ℕ
  | 0 :: 0 :: l => 0 :: 0 :: 1 :: step l
  | 1 :: l => 1 :: 0 :: step l
  | x :: l => x :: step l
  | [] => []

def positions : Set ℕ :=
  {j | 1 ≤ j ∧ ∀ᶠ k : ℕ in atTop, (step^[k] [0, 0])[j - 1]? = some 1}

theorem main : ∃ (a : ℕ → ℕ) (m : ℝ),
    StrictMonoOn a (Set.Ici 1) ∧ a '' (Set.Ici 1) = positions ∧
    (0.78 ≤ m ∧ m < 0.79) ∧
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 m) ∧
    ∀ n : ℕ, 1 ≤ n →
      -1 < (a n : ℝ) / n - m ∧ (a n : ℝ) / n - m < 1 := by
  sorry

end OMA.S_oeis_a285303_c2
