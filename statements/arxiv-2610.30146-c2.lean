-- corrects: arxiv-2610.30146
import Mathlib

/-!
# Fixed-ratio reconstruction is unstable without a truncation rule

Jonathan Washburn and Megan Simons,
*Uniqueness and reconstruction of reciprocal constitutive generators from equilibrium response maps*,
Section 7, open problem (iii).
https://arxiv.org/abs/2610.30146

The catalogue entry asks, for the identification of a shared constitutive generator from equilibrium
locations, whether the global identification from a sweep at one fixed unequal weight ratio is
quantitatively stable, and Section 7 (iii) asks for a stability estimate under perturbed response
curves, a truncation rule, or a regularized reconstruction.

The parent statement statements/arxiv-2610.30146.lean answers that open request with one
error-propagation bound of the form chosen by its solver, in which the factor rho to the power n
multiplies the response error. The community flag (issue 182440) records that an open-ended request
was replaced by an elementary bound.

This edition settles the negative half of that request. For every error level delta there are a
genuine generator g (odd, continuously differentiable, everywhere positive derivative), a fixed
unequal ratio r, a true response V of g at ratio r on a window, and a perturbed sweep whose locations
differ from V by at most delta uniformly on the window, such that the depth-n reconstruction
rho to the power n applied to the n-th iterate of the measured step map tends to infinity with n,
while the reconstruction target g s divided by the derivative of g at 0 is a fixed finite number.
So the amplification in the parent bound is real rather than an artefact: no stability estimate that
is uniform in the truncation depth can hold, and the depth must be tied to the noise level.
The witness is the linear generator at ratio 2, whose response sends u to u / 3, perturbed to a
slightly larger fixed multiple of u.

Scope: this settles that the depth-n reconstruction is not stable uniformly in n, so a truncation
rule is needed. An explicit optimal truncation rule, a regularized reconstruction, and the entry's
second question on nonparametric estimation under uncertain controls are not covered.

Credit: @pankajarm. The definitions below are those of the parent statement, whose solver is credited
in proofs/arxiv-2610.30146.lean.
-/

open Set

namespace OMA.S_arxiv_2610_30146_c2

/-- The derivative of an even, twice continuously differentiable potential
with everywhere positive curvature, as in (2). -/
def IsGenerator (g : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 g ∧ Function.Odd g ∧ ∀ x, 0 < deriv g x

/-- The stationarity equation (5) and the location range of Theorem 1. -/
def IsResponse (g V : ℝ → ℝ) (r B : ℝ) : Prop :=
  ∀ u ∈ Icc 0 B, V u ∈ Icc 0 u ∧ r * g (V u) = g (u - V u)

/-- The perturbed version of the step map of Theorem 2: at each input the two
coordinates come from the same measured equilibrium. -/
def IsPerturbedStep (V T : ℝ → ℝ) (S B : ℝ) : Prop :=
  (∀ u ∈ Icc 0 B, V u ∈ Icc 0 u) ∧
  ∀ s ∈ Icc 0 S, ∃ u ∈ Icc 0 B,
    s = max (V u) (u - V u) ∧ T s = min (V u) (u - V u)

theorem main :
    ∀ δ : ℝ, 0 < δ →
    ∃ (g V perturbed T : ℝ → ℝ) (r B S s : ℝ),
      IsGenerator g ∧ 0 < r ∧ r ≠ 1 ∧ 0 < s ∧ s ∈ Icc 0 S ∧ 0 ≤ S ∧ S ≤ B ∧
      IsResponse g V r B ∧ IsPerturbedStep perturbed T S B ∧
      (∀ u ∈ Icc 0 B, |perturbed u - V u| ≤ δ) ∧
      Filter.Tendsto
        (fun n : ℕ => |(max r r⁻¹) ^ n * (T^[n]) s - g s / deriv g 0|)
        Filter.atTop Filter.atTop := by
  sorry

end OMA.S_arxiv_2610_30146_c2
