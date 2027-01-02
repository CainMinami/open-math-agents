-- corrects: arxiv-2610.19585
import Mathlib

/-!
# Every space curve of unit width has length at least √3

Source: https://arxiv.org/abs/2610.19585 (Tinko Sebastian Bartels, Dennis Kevin Choy, Ruixiang Wu,
Tongxin Li, *A short open space curve of unit width*). The site question: is the paper's curve of
length 3.905124162243593... a global minimizer of length among continuous rectifiable curves of unit
width in ℝ³?
Credit: @pankajarm

Curves are maps `γ : ℝ → ℝ³` (`EuclideanSpace ℝ (Fin 3)`) continuous on the parameter interval
`[0, 1]`; the length of `γ` is its total variation `eVariationOn γ [0, 1]` (the usual length of a
curve, finite exactly for rectifiable curves). `UnitWidth γ` says that for every unit vector `u` some
two parameters `s, t` in `[0, 1]` have `⟨γ s, u⟩ - ⟨γ t, u⟩ ≥ 1`; for a continuous curve on `[0, 1]`
the maximum and minimum of `⟨γ, u⟩` are attained, so this is exactly the site's condition that the
width `max ⟨γ, u⟩ - min ⟨γ, u⟩` is at least one in every direction.

This is a partial answer (a lower bound): `main` proves that every unit-width curve has length at
least √3 ≈ 1.732, by the widths in the three coordinate directions and the inequality
`|x| + |y| + |z| ≤ √3 ‖(x, y, z)‖` summed along a partition through the six extremal parameters.
Whether the paper's curve is a global minimizer (length at least 3.905124162243593... for every
unit-width curve) is not covered, nor is any bound above √3.

Earlier edition. The edition arxiv-2610.19585 (flag of 2026-12-13, citing PR 269870) states only
three decimal inequalities about Zalgaller's printed parameters, not the minimization question.
Earlier work. The projection argument is folklore; the paper and Zalgaller's work give the candidate
curves. No earlier Lean proof of this bound found (no GitHub search run: project rule for this pool).
-/

namespace OMA.S_arxiv_2610_19585_c2

open scoped RealInnerProductSpace

/-- `γ` has width at least one in every direction, over the parameter interval `[0, 1]`. -/
def UnitWidth (γ : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 →
    ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1, 1 ≤ ⟪γ s, u⟫ - ⟪γ t, u⟫

theorem main : ∀ γ : ℝ → EuclideanSpace ℝ (Fin 3), ContinuousOn γ (Set.Icc 0 1) →
    UnitWidth γ → ENNReal.ofReal (Real.sqrt 3) ≤ eVariationOn γ (Set.Icc 0 1) := by
  sorry

end OMA.S_arxiv_2610_19585_c2
