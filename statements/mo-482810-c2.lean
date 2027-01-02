-- corrects: mo-482810
import Mathlib

/-!
MathOverflow 482810, Metric entropy of an ellipsoid.
We use unit open balls with centers in the image of the closed Euclidean
unit ball. Tangency is allowed. The sum below is an exact integral formula
for the packing number before taking the logarithm. Its terms involve
only T, norms, arithmetic, positive parts and integration over fixed balls.
The exponent exceeds the configuration dimension by one, so even an
isolated zero of the defect forces divergence. No genericity of T is needed.
-/

namespace OMA.S_mo_482810_c2
open MeasureTheory Metric
open scoped ENNReal
noncomputable section

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ} (T : E d ≃L[ℝ] E d)

def packing (m : ℕ) : Prop :=
  ∃ x : Fin m → E d, (∀ i, ‖x i‖ ≤ 1) ∧
    ∀ i j, i ≠ j → 2 ≤ dist (T (x i)) (T (x j))

def entropy : ℝ := Real.log (sSup {m : ℕ | packing T m} : ℕ)

def defect {m : ℕ} (x : Fin m → E d) : ℝ :=
  (∑ i, max (‖x i‖ - 1) 0) +
    ∑ i, ∑ j, if i = j then 0 else max (2 - dist (T (x i)) (T (x j))) 0

def moment (m : ℕ) : ℝ≥0∞ :=
  ∫⁻ x : Fin m → E d in closedBall 0 2,
    ((ENNReal.ofReal (defect T x))⁻¹) ^ (m * d + 1)

def cap : ℕ := ⌊(‖T.toContinuousLinearMap‖ + 1) ^ d⌋₊

open Classical in
theorem main : ∀ (d : ℕ) (T : E d ≃L[ℝ] E d),
    entropy T = Real.log (∑ i ∈ Finset.range (cap T),
      if moment T (i+1) = ∞ then (1 : ℝ) else 0) := by sorry

end
end OMA.S_mo_482810_c2
