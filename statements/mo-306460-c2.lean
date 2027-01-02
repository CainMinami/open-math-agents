-- corrects: mo-306460
import Mathlib

/-!
MathOverflow 306460, Fabrice Pautot. A sufficient covariance condition
for a numerical approximation on arbitrarily long ordered grids.

For N = n+1 coordinates, write u = i/n and r = e_i - (1-u)e_0 - u e_n.
Require rᵀμ ≤ 0 and rᵀΣr ≤ v for every i. These are the mean and
variance of the chord residual below. Only the diagonal and two boundary
columns are needed. There is no independence or bandwidth requirement.

For example X_i = (1-u)A + u B + Z_i with independent standard normal
A,B and independent centered Gaussian noise of variance s² independent of A,B
has v = 2s² and dense, full-rank covariance for s > 0. More generally
the residuals may have arbitrary mutual correlations.

Use the probability p of a positive endpoint difference. The one-based
index is 1+nY, so the estimates are 1+np and n²p(1-p), with errors
at most nδ and 2n²δ. Only univariate normal probabilities are needed.
For v > 0 choose t = aη/v, giving a tail term N exp(-(aη)²/(2v)).
For a fixed nondegenerate endpoint law the bounds on normalized moments
can thus be made small when v log N is small. Any measurable tie rule works.
-/

namespace OMA.S_mo_306460_c2

open MeasureTheory ProbabilityTheory
noncomputable section

abbrev Grid (n : ℕ) := Fin (n + 1) → ℝ

def pos {n : ℕ} (i : Fin (n + 1)) : ℝ := (i.val : ℝ) / n

def coord {n : ℕ} (i : Fin (n + 1)) : Grid n →L[ℝ] ℝ := ContinuousLinearMap.proj i

def gap (n : ℕ) : Grid n →L[ℝ] ℝ :=
  coord (Fin.last n) - coord 0

def residual {n : ℕ} (i : Fin (n + 1)) : Grid n →L[ℝ] ℝ :=
  coord i - coord 0 - pos i • gap n

def endpointLaw {n : ℕ} (P : Measure (Grid n)) : Measure ℝ :=
  gaussianReal (∫ x, gap n x ∂P) (variance (gap n) P).toNNReal

theorem main : ∀ (n : ℕ), 0 < n → ∀ (P : Measure (Grid n)), IsGaussian P →
    ∀ (I : Grid n → Fin (n + 1)), Measurable I →
    (∀ᵐ x ∂P, ∀ j, x j ≤ x (I x)) →
    ∀ (v a η t : ℝ), 0 ≤ v → 0 < a → 0 ≤ η → 0 ≤ t →
    (∀ i, (∫ x, residual i x ∂P) ≤ 0) →
    (∀ i, variance (residual i) P ≤ v) →
    let Y := fun x => pos (I x)
    let p := (endpointLaw P).real (Set.Ioi 0)
    let δ := η + ((endpointLaw P).real (Set.Icc (-a) a) +
      (n + 1 : ℝ) * Real.exp (-t * (a * η) + v * t ^ 2 / 2))
    |(∫ x, Y x ∂P) - p| ≤ δ ∧ |variance Y P - p * (1 - p)| ≤ 2 * δ := by
  sorry

end
end OMA.S_mo_306460_c2
