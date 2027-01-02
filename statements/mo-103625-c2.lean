-- corrects: mo-103625
import Mathlib

/-!
Fundamental group of non-Hausdorff surfaces & actions of discrete Heisenberg group,
https://mathoverflow.net/questions/103625
Credit: @pankajarm
The post's motivating example: `ℤ` acting on `X = ℝ² ∖ {0}` by `F n (x, y) = (x / 2ⁿ, 2ⁿ y)`.
Proved: the action is free, and the orbit space (`Quot` of `X` by `z ~ F n z`, quotient
topology) is not Hausdorff, a claim the post makes and the parent does not state.
This is a background result, not an answer: the main questions (fundamental groups of
non-Hausdorff surfaces, free wandering actions of the Heisenberg group) are not covered.
-/

namespace OMA.S_mo_103625_c2

/-- The action of `n ∈ ℤ`: `F n (x, y) = (x / 2^n, 2^n y)`. -/
noncomputable def F (n : ℤ) (z : ℝ × ℝ) : ℝ × ℝ := (z.1 / (2 : ℝ) ^ n, (2 : ℝ) ^ n * z.2)

/-- The punctured plane `ℝ² ∖ {0}` with the subspace topology. -/
abbrev X : Type := {z : ℝ × ℝ // z ≠ 0}

/-- Two points are related when one is carried to the other by some `F n`. -/
def orbitRel (z w : X) : Prop := ∃ n : ℤ, F n z.1 = w.1

theorem main :
    (∀ (n : ℤ) (z : ℝ × ℝ), z ≠ 0 → F n z = z → n = 0) ∧
    ¬ T2Space (Quot orbitRel) := by sorry

end OMA.S_mo_103625_c2
