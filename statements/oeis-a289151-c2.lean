-- corrects: oeis-a289151
import Mathlib

/-!
OEIS A289151 and A289235, Clark Kimberling (OEIS Foundation, CC BY-SA 4.0).
https://oeis.org/A289151 and https://oeis.org/A289235

Use the coordinatewise limit of the successive StringReplace words.
The prefix 0010 persists from the first pass. A shared prefix of length
k ≥ 4 yields at least 3 floor(k/2) > k common output letters from complete
pairs (there are no adjacent ones), so every coordinate stabilizes.
The decimal prefix 1.56... denotes the interval [1.56, 1.57).
-/
namespace OMA.S_oeis_a289151_c2

open Filter Topology

def step : List Bool → List Bool
  | false :: false :: l => false :: false :: true :: false :: step l
  | false :: true :: l => true :: false :: false :: step l
  | true :: false :: l => false :: false :: false :: step l
  | x :: l => x :: step l
  | [] => []

def iter : ℕ → List Bool
  | 0 => [false, false]
  | n + 1 => step (iter n)

/-- Zero-based coordinates carrying a one in A289235. -/
def isOne (i : ℕ) : Prop := ∀ᶠ k in atTop, (iter k)[i]? = some true

/-- One-based positions of ones, numbered starting at one. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth isOne (n - 1) + 1

theorem main : ∃ m : ℝ, (1.56 ≤ m ∧ m < 1.57) ∧
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 m) ∧
    ∀ n : ℕ, 1 ≤ n →
      -1 < m - (a n : ℝ) / n ∧ m - (a n : ℝ) / n < 2 := by sorry

end OMA.S_oeis_a289151_c2
