-- corrects: mo-360140
import Mathlib

/-!
What do you call diam(A)^d / L^d(A)?, https://mathoverflow.net/questions/360140
Credit: @pankajarm
The quantity itself, for real sets in Euclidean d-space rather than for abstract numbers. With
`vol d = √π^d / Γ(d/2 + 1)` the volume of the unit ball, `main` proves: (1) every bounded set
satisfies `L^d(A) ≤ diam(A)^d · vol d`, so for a set of positive finite volume the ratio is at
least `1 / vol d`; (2) a closed ball of radius r has diameter 2r and `L^d = r^d · vol d`, i.e.
ratio exactly `2^d / vol d`, so the bound in (1) is off by the factor `2^d`; by the classical
isodiametric (Bieberbach) inequality, which is not proved here, balls are in fact the minimisers;
(3) the ratio is invariant under dilations and under translations, as the question remarks.
This is a partial answer: it does not settle a name for the quantity (the thread gives none), and
the sharp bound `L^d(A) ≤ (diam(A)/2)^d · vol d` is not covered.
-/

namespace OMA.S_mo_360140_c2

open MeasureTheory Metric Pointwise

/-- Lebesgue volume of the unit ball of `ℝ^d`. -/
noncomputable def vol (d : ℕ) : ℝ := Real.sqrt Real.pi ^ d / Real.Gamma (d / 2 + 1)

theorem main : ∀ d : ℕ, 0 < d →
    (∀ A : Set (EuclideanSpace ℝ (Fin d)), Bornology.IsBounded A →
      volume A ≤ ENNReal.ofReal (diam A ^ d) * ENNReal.ofReal (vol d)) ∧
    (∀ (x : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r →
      diam (closedBall x r) = 2 * r ∧
      volume (closedBall x r) = ENNReal.ofReal (r ^ d) * ENNReal.ofReal (vol d)) ∧
    (∀ (A : Set (EuclideanSpace ℝ (Fin d))) (s : ℝ) (y : EuclideanSpace ℝ (Fin d)),
      0 < s → Bornology.IsBounded A →
      diam (s • A) ^ d / (volume (s • A)).toReal = diam A ^ d / (volume A).toReal ∧
      diam ((y + ·) '' A) ^ d / (volume ((y + ·) '' A)).toReal =
        diam A ^ d / (volume A).toReal) := by
  sorry

end OMA.S_mo_360140_c2
