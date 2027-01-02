-- corrects: oeis-a289113
import Mathlib

/-!
# The zero positions of Kimberling's word

Clark Kimberling, OEIS A289113 and A289112 (OEIS Foundation, CC BY-SA 4.0).
https://oeis.org/A289113 and https://oeis.org/A289112

We use the original left-to-right replacement and count positions from one.
A position is read from the limit word by requiring it to stabilize in the iterates.
Existence of these positions is part of the assertion.

The printed upper bound on the ratio is incompatible with its proposed limit.
We determine the limit as the root of m³ = (m + 1)² in [2.14, 2.15)
and state explicitly that the printed upper bound
fails eventually. Following the error bounds in related entries such as A288998,
we also give the bound on the difference from the limit, with equality at the
upper endpoint precisely for the two initial zeros.
-/

namespace OMA.S_oeis_a289113_c2

open Filter Topology

def step : List ℕ → List ℕ
  | 0 :: 0 :: l => 0 :: 0 :: 1 :: 0 :: step l
  | 0 :: 1 :: l => 0 :: 1 :: 1 :: step l
  | 1 :: 0 :: l => 0 :: 0 :: 1 :: step l
  | x :: l => x :: step l
  | [] => []

def iter : ℕ → List ℕ
  | 0 => [0, 0]
  | n + 1 => step (iter n)

/-- Eventually the n-th zero occurs at position p, both indices starting at one. -/
def position (n p : ℕ) : Prop :=
  ∀ᶠ k in atTop, ∃ u v : List ℕ, iter k = u ++ 0 :: v ∧
    u.length + 1 = p ∧ u.count 0 + 1 = n

noncomputable def a (n : ℕ) : ℕ := sInf {p | position n p}

theorem main : ∃ m : ℝ, (2.14 ≤ m ∧ m < 2.15) ∧
    m^3 = (m + 1)^2 ∧
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 m) ∧
    (∀ᶠ n : ℕ in atTop, m - 1 < (a n : ℝ) / n) ∧
    ∀ n : ℕ, 1 ≤ n → position n (a n) ∧
      0 < m - (a n : ℝ) / n ∧ m - (a n : ℝ) / n ≤ m - 1 ∧
      (m - (a n : ℝ) / n = m - 1 ↔ n ≤ 2) := by
  sorry

end OMA.S_oeis_a289113_c2
