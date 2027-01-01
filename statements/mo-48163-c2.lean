-- corrects: mo-48163
import Mathlib

/-!
# The plane cut by grids
https://mathoverflow.net/questions/48163

We study the zero cell of the random tessellation, sampling pieces by area.
Each grid has three independent uniform parameters in [0,1). The first gives
the angle in quarter turns (the period of a square grid), the other two give
the origin's coordinates within its unit square. Half-open edges break ties.
-/
open MeasureTheory Set
open scoped ENNReal Real
namespace OMA.S_mo_48163_c2

abbrev Grid := ℝ × ℝ × ℝ

noncomputable def gridLaw : Measure Grid :=
  let μ := volume.restrict (Ico (0 : ℝ) 1)
  μ.prod (μ.prod μ)

def inTile (g : Grid) (x : ℝ × ℝ) : Prop :=
  let a := g.1 * (π / 2)
  g.2.1 + Real.cos a * x.1 + Real.sin a * x.2 ∈ Ico (0 : ℝ) 1 ∧
  g.2.2 + Real.cos a * x.2 - Real.sin a * x.1 ∈ Ico (0 : ℝ) 1

noncomputable def area {n : ℕ} (g : Fin n → Grid) : ℝ≥0∞ :=
  volume {x | ∀ i, inTile (g i) x}

/-- Two-sided tail estimates for the area A of the origin piece.
At radius r the lower and upper bounds use concentric squares of
half-widths r/2 and 2r. Taking r = c/n gives the inverse-square scale. -/
theorem main : ∀ n : ℕ, 0 < n →
    Measurable (area (n := n)) ∧
    ∀ r : ℝ, 0 ≤ r → r ≤ 1/2 →
      (ENNReal.ofReal ((1 - 2*r)^2))^n ≤
        (Measure.pi fun _ : Fin n => gridLaw) {g | ENNReal.ofReal (r^2) ≤ area g} ∧
      (Measure.pi fun _ : Fin n => gridLaw) {g | ENNReal.ofReal (16*r^2) < area g} ≤
        4 * (ENNReal.ofReal (1 - r/3))^n := by sorry

end OMA.S_mo_48163_c2
