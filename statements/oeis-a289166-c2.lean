-- corrects: oeis-a289166
import Mathlib

/-!
# OEIS A289166 (Clark Kimberling, https://oeis.org/A289166)
The zero positions in A289165 start with 1, 2. Thus the conjectured strict
upper bound needs equality at exactly these two indices. We retain the
limit and the strict lower bound at every positive index.
The fixed point formulation follows Sudharsan Rajendiran's A289167.
-/

namespace OMA.S_oeis_a289166_c2

/-- One application of the mapping 00->0010, 01->100, 10->001. -/
def step : List ℕ → List ℕ
  | 0 :: 0 :: t => [0, 0, 1, 0] ++ step t
  | 0 :: 1 :: t => [1, 0, 0] ++ step t
  | 1 :: 0 :: t => [0, 0, 1] ++ step t
  | x :: t => x :: step t
  | [] => []

/-- The k-th iterate of the mapping, starting with 00. -/
def w (k : ℕ) : List ℕ := step^[k] [0, 0]

/-- `x` is the fixed point: each letter is eventually stable in the iterates. -/
def IsFixedPoint (x : ℕ → ℕ) : Prop :=
  ∀ i : ℕ, ∀ᶠ k in Filter.atTop, (w k)[i]? = some (x i)

/-- One-based position of the n-th zero, for positive n. -/
noncomputable def a (x : ℕ → ℕ) (n : ℕ) : ℕ := Nat.nth (fun i => x i = 0) (n - 1) + 1

theorem main : ∃ x : ℕ → ℕ, IsFixedPoint x ∧ ∃ m : ℝ, 1.42 ≤ m ∧ m < 1.43 ∧
    Filter.Tendsto (fun n : ℕ => (a x n : ℝ) / n) Filter.atTop (nhds m) ∧
    ∀ n : ℕ, 1 ≤ n →
      -1 < m - (a x n : ℝ) / n ∧
      (n ≤ 2 → m - (a x n : ℝ) / n = m - 1) ∧
      (3 ≤ n → m - (a x n : ℝ) / n < m - 1) := by sorry

end OMA.S_oeis_a289166_c2
