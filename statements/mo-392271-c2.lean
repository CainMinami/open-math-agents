-- corrects: mo-392271
import Mathlib

/-!
# High-dimensional eigenvalue estimates for the spherical distance kernel

MathOverflow 392271, https://mathoverflow.net/questions/392271

For each fixed γ > 0 (in particular 1 and 2) we estimate the leading eigenvalue
to additive order 1/d and give matching bounds of order 1/d simultaneously
for indices 2 through d+1. This includes every fixed index as d grows.
The upper bound holds for the entire remaining positive spectrum.

We use the counting formulation of ordered eigenvalues. At a positive threshold r,
λⱼ ≥ r means there are j independent eigenfunctions with eigenvalues ≥ r.
Continuous representatives suffice here. The continuous kernel on the compact
sphere maps L² into continuous functions, so every nonzero eigenvalue admits
such representatives. The uniform law has full support, hence independence
of continuous functions agrees with independence in L². Counting above positive
thresholds also makes sense for γ > 2 without assuming positive semidefiniteness.
-/

open MeasureTheory
noncomputable section
namespace OMA.S_mo_392271_c2

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev S (d : ℕ) := Metric.sphere (0 : E d) 1

/-- Orthogonal invariance of the probability law on the unit sphere. -/
def Uniform {d : ℕ} (μ : Measure (S d)) : Prop :=
  ∀ (U : E d ≃ₗᵢ[ℝ] E d) (g : E d → ℝ),
    (∫ y : S d, g (U y.val) ∂μ) = ∫ y : S d, g y.val ∂μ

def T {d : ℕ} (μ : Measure (S d)) (γ : ℝ) (f : S d → ℝ) (x : S d) : ℝ :=
  ∫ y : S d, Real.exp (-(‖x.val - y.val‖ ^ γ)) * f y ∂μ

/-- At least j eigenvalues at or above r, counting multiplicity. -/
def AtLeast {d : ℕ} (μ : Measure (S d)) (γ : ℝ) (j : ℕ) (r : ℝ) : Prop :=
  ∃ f : Fin j → S d → ℝ, LinearIndependent ℝ f ∧
    ∀ i, Continuous (f i) ∧ ∃ l : ℝ, r ≤ l ∧ ∀ x, T μ γ (f i) x = l * f i x

theorem main :
    ∀ γ : ℝ, 0 < γ → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∃ D : ℕ, ∀ d : ℕ, D ≤ d → ∀ (μ : Measure (S d)) [IsProbabilityMeasure μ],
        Uniform μ →
        ∃ a : ℝ, 0 < a ∧ |a - Real.exp (-(2 ^ (γ / 2)))| ≤ C / d ∧
          (∀ x, T μ γ (fun _ => 1) x = a) ∧
          (∀ r : ℝ, AtLeast μ γ 1 r → r ≤ a) ∧
          (∀ j : ℕ, 2 ≤ j → j ≤ d + 1 → AtLeast μ γ j (c / d)) ∧
          (∀ j : ℕ, 2 ≤ j → ∀ r : ℝ, AtLeast μ γ j r → r ≤ C / d) := by
  sorry

end OMA.S_mo_392271_c2
