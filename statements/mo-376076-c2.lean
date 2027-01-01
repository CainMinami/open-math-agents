-- corrects: mo-376076
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# A simple negative periodic eigenvalue and a sharp weighted test

Source: https://mathoverflow.net/questions/376076

For -u'' - f u = μ u with periodic endpoint conditions, the question asks
for mild hypotheses implying the existence of a simple negative eigenvalue.
The first edition treats a positive constant potential and omits simplicity.

The equivalence gives an exact variational condition. The weighted test uses
only f, one positive weight p and its first derivative. For nonzero f it
suffices that 4 t ∫ f p ≥ ∫ (p')², where 0 < t ≤ p throughout the interval.
With p = t = 1, every nonzero f of nonnegative mean qualifies. Increasing
the coefficient 4 fails on every interval, even for smooth examples.

The length L can be any positive real number, including 2π. The potential
need only be continuous, with no condition relating its endpoint values.
Functions on the real line represent functions on [0,L]. Derivatives on
the interior have continuous extensions to both endpoints. All boundary,
nonzero and scalar-multiple conditions are imposed on this closed interval.
-/

namespace OMA.S_mo_376076_c2

open Set

/-- A real C¹ function on the interval and its derivative, with equal endpoint values.
Derivatives in the interior and continuous extensions allow arbitrary endpoint data
for the potential. -/
def Trial (L : ℝ) (u v : ℝ → ℝ) : Prop :=
  u 0 = u L ∧ ContinuousOn u (Icc 0 L) ∧ ContinuousOn v (Icc 0 L) ∧
    ∀ x ∈ Ioo 0 L, HasDerivAt u (v x) x

/-- A real periodic eigenfunction and its derivative. The zero solution is allowed. -/
def Mode (L : ℝ) (f : ℝ → ℝ) (μ : ℝ) (u v : ℝ → ℝ) : Prop :=
  Trial L u v ∧ v 0 = v L ∧ ∀ x ∈ Ioo 0 L, HasDerivAt v (-(μ + f x) * u x) x

/-- There is a nonzero eigenfunction and all eigenfunctions are its scalar multiples. -/
def Simple (L : ℝ) (f : ℝ → ℝ) (μ : ℝ) : Prop :=
  ∃ u v, Mode L f μ u v ∧ (∃ x ∈ Icc 0 L, u x ≠ 0) ∧
    ∀ w z, Mode L f μ w z → ∃ b : ℝ, ∀ x ∈ Icc 0 L, w x = b * u x ∧ z x = b * v x

noncomputable def energy (L : ℝ) (f u v : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, f x * u x ^ 2 - v x ^ 2

/-- The weighted sign test with coefficient B, for every continuous potential and
every positive C¹ periodic test weight p bounded below by a positive constant t. -/
def WeightedTest (L B : ℝ) : Prop :=
  ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 L) → (∃ x ∈ Icc 0 L, f x ≠ 0) →
  ∀ (p z : ℝ → ℝ) (t : ℝ), Trial L p z → 0 < t → (∀ x ∈ Icc 0 L, t ≤ p x) →
    (∫ x in (0 : ℝ)..L, z x ^ 2) ≤ B * t * (∫ x in (0 : ℝ)..L, f x * p x) →
      ∃ μ : ℝ, μ < 0 ∧ Simple L f μ

theorem main :
    ∀ L : ℝ, 0 < L →
    (∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 L) →
      ((∃ μ : ℝ, μ < 0 ∧ Simple L f μ) ↔ ∃ w z, Trial L w z ∧ 0 < energy L f w z)) ∧
    WeightedTest L 4 ∧ ∀ B : ℝ, 4 < B → ¬ WeightedTest L B := by
  sorry

end OMA.S_mo_376076_c2
