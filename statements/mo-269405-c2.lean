-- corrects: mo-269405
import Mathlib

/-!
"Interesting approximate identity", https://mathoverflow.net/questions/269405
Credit: @pankajarm
The question asks if the closeness of `I = ∫ x in 0..1, x ^ 2 * (π - x) / (π * sin x)` to `sin (13π/46) - sin (6π/53)`
is a coincidence or has a reason. Comments by Douglas Zare and Terry Tao say that close values of such formulas exist for
any number. `main` proves a version of this for differences of two sines. (1) For every real `y` in `[0, 1]` and every
`m ≥ 1` there are integers `a, c` in `[0, m]` such that `sin (π a / (2 m)) - sin (π c / (2 m))` differs from `y` by at
most `7 / (m * √m)`. (2) `I` lies in `[0, 1]`, so this holds for `I`, by no special property of `I`.
This is a partial answer: the bound is a worst case one, and it is far weaker than the relative precision `3 * 10 ^ (-10)`
seen in the question, so it does not explain that precision or exclude a special reason for it. The numerical claim
itself is not proved here.
-/

namespace OMA.S_mo_269405_c2

/-- The integral in the question. -/
noncomputable def I : ℝ := ∫ x in (0 : ℝ)..1, x ^ 2 * (Real.pi - x) / (Real.pi * Real.sin x)

/-- `y` is approximated up to `δ` by a difference of sines at two points of the form `π a / (2 m)` in `[0, π / 2]`. -/
def ApproxBySines (y : ℝ) (m : ℕ) (δ : ℝ) : Prop :=
  ∃ a c : ℕ, a ≤ m ∧ c ≤ m ∧
    |y - (Real.sin (Real.pi * a / (2 * m)) - Real.sin (Real.pi * c / (2 * m)))| ≤ δ

theorem main :
    (∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ m : ℕ, 1 ≤ m → ApproxBySines y m (7 / (m * √m))) ∧
    (I ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ m : ℕ, 1 ≤ m → ApproxBySines I m (7 / (m * √m))) := by sorry

end OMA.S_mo_269405_c2
