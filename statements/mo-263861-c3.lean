-- corrects: mo-263861-c2
import Mathlib

/-!
Source: https://mathoverflow.net/questions/263861

The MathOverflow question asks for the 4-dimensional Lebesgue measure of the 2-hop ellipse
`E_2 = {(x_1, x_2) ∈ (ℝ²)² : ‖p - x_1‖ + ‖x_1 - x_2‖ + ‖x_2 - q‖ ≤ L}`
as a function of `‖p - q‖` and `L`, and for the natural generalization to the 2k-dimensional
Lebesgue measure of k-hop ellipses `E_k` in `(ℝ²)^k`.

The previous edition `mo-263861-c2` established only coarse two-sided bounds differing by a factor
of `(4 k^2)^k` rather than the exact volume. This edition gives the exact closed-form formula for
the 2k-dimensional Lebesgue measure of `E_k` for all `k` (in particular,
`π² / 210 * (L² - d²) * (5 L² - d²)` for `k = 2` when `d = ‖p - q‖ ≤ L`).
-/

open MeasureTheory
open scoped ENNReal

namespace OMA.S_mo_263861_c3

/-- The Euclidean plane `ℝ²` equipped with its standard Euclidean distance and Lebesgue measure. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Total Euclidean length of the polygonal path from `p` through `xs 0, ..., xs (k-1)` to `q`. -/
noncomputable def pathLength : (k : ℕ) → Plane → Plane → (Fin k → Plane) → ℝ
  | 0, p, q, _ => dist p q
  | k + 1, p, q, xs => dist p (xs 0) + pathLength k (xs 0) q (fun j => xs j.succ)

/-- The `2k`-dimensional Lebesgue measure of the `k`-hop ellipse with foci `p`, `q` and length `L`. -/
noncomputable def hopVolume (k : ℕ) (p q : Plane) (L : ℝ) : ℝ≥0∞ :=
  volume {xs : Fin k → Plane | pathLength k p q xs ≤ L}

/-- Closed-form expression for the `2k`-dimensional Lebesgue measure of the `k`-hop ellipse
with focal distance `d` and length parameter `L`. -/
noncomputable def hopVolumeFormula (k : ℕ) (d L : ℝ) : ℝ :=
  if L < d then 0
  else
    Real.pi ^ k / ((3 * k + 1).factorial : ℝ) * (Real.sqrt (L ^ 2 - d ^ 2)) ^ k *
      ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℝ) *
          (∏ m ∈ Finset.range j, ((3 * k : ℝ) - 2 * (m : ℝ))) *
          (∏ m ∈ Finset.range (k - j), ((3 * k : ℝ) - 2 * (m : ℝ))) *
          (L - d) ^ (k - j) * (L + d) ^ j)

/-- Exact closed-form formula for the 4-dimensional Lebesgue measure of the 2-hop ellipse and
for the `2k`-dimensional Lebesgue measure of the `k`-hop ellipse for every `k : ℕ`. -/
theorem main :
    (∀ (p q : Plane) (L : ℝ), dist p q ≤ L →
      hopVolume 2 p q L =
        ENNReal.ofReal (Real.pi ^ 2 / 210 * (L ^ 2 - dist p q ^ 2) *
          (5 * L ^ 2 - dist p q ^ 2))) ∧
    (∀ (k : ℕ) (p q : Plane) (L : ℝ),
      hopVolume k p q L = ENNReal.ofReal (hopVolumeFormula k (dist p q) L)) := by
  sorry

end OMA.S_mo_263861_c3
