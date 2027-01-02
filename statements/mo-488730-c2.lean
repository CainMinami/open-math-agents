-- corrects: mo-488730
import Mathlib

/-!
Which function does this cross section optimize?, https://mathoverflow.net/questions/488730
Credit: @pankajarm
Partial answer, for one of the objectives the question proposes (height of the centre of mass at fixed volume).
The earlier edition put no bound on width or height, so a pure rescaling decided it; here the width is at most
`W` and the height at most `H`. A cross section is given by its width `w y` at height `y ∈ [0, H]`, its area
is `W * h`, and its centre of mass has height `(∫ y * w y) / (W * h)`. Then this height is at least `h / 2`,
with equality exactly when `w = W` below height `h` and `w = 0` above it (almost everywhere). So under a width
limit this objective alone selects a flat-topped rectangle, not a rounded tanker section. Other objectives
(wall material, sloshing, liquid surface, strength) and the identification of the real shape are not covered.
-/

namespace OMA.S_mo_488730_c2

open MeasureTheory

/-- Height of the centre of mass of the section with width `w y` at height `y`, `0 ≤ y ≤ H`. -/
noncomputable def centroid (H : ℝ) (w : ℝ → ℝ) : ℝ :=
  (∫ y in (0 : ℝ)..H, y * w y) / (∫ y in (0 : ℝ)..H, w y)

theorem main : ∀ (W H h : ℝ) (w : ℝ → ℝ), 0 < W → 0 < h → h ≤ H →
    IntervalIntegrable w volume 0 H → (∀ y, 0 ≤ w y ∧ w y ≤ W) →
    (∫ y in (0 : ℝ)..H, w y) = W * h →
    h / 2 ≤ centroid H w ∧
    (centroid H w = h / 2 ↔
      ∀ᵐ y ∂(volume.restrict (Set.Ioc 0 H)), w y = if y ≤ h then W else 0) := by
  sorry

end OMA.S_mo_488730_c2
