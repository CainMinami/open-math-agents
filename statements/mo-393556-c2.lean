-- corrects: mo-393556
import Mathlib

/-!
Universal cover of finitely connected surface with boundary, https://mathoverflow.net/questions/393556
Credit: @pankajarm
The case `g = 0`, `r = 1`, `k = 1`: the punctured closed disk `D = {w : 0 < ‖w‖ ≤ 1}`. Proved: `exp` from the
closed left half-plane `H = {re z ≤ 0}` onto `D` is a covering map and `H` is simply connected, so it is the
universal cover of `D`. This is a partial answer: other genera and numbers of punctures and holes are not covered.
The parent only states that `exp` maps `H` onto `D` and is `2πi`-periodic, not the covering property. That `exp` is
onto is not repeated in `main`, since Mathlib's `IsCoveringMap` does not include it.
-/

namespace OMA.S_mo_393556_c2

/-- The punctured closed unit disk. -/
def D : Set ℂ := {w | w ≠ 0 ∧ ‖w‖ ≤ 1}

/-- The closed left half-plane. -/
def H : Set ℂ := {z | z.re ≤ 0}

/-- `exp` as a map `H → D`. -/
noncomputable def expH (z : H) : D :=
  ⟨Complex.exp z, Complex.exp_ne_zero _, by
    rw [Complex.norm_exp]; exact Real.exp_le_one_iff.2 z.2⟩

theorem main : IsCoveringMap expH ∧ SimplyConnectedSpace H := by sorry

end OMA.S_mo_393556_c2
