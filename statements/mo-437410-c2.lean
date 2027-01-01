-- corrects: mo-437410
import Mathlib

/-!
# A coercive Pohozaev identity on the unit ball

https://mathoverflow.net/questions/437410

The multiplier ⟪x,A∇u⟫ - t u gives the original identity at t = 0.
For one positive t = K depending only on the coefficients and ellipticity,
the volume density dominates the Dirichlet density. Completing the boundary
square gives a Robin trace opposite the tangential and Dirichlet traces.
No sign condition on derivatives of A is needed.
-/

namespace OMA.S_mo_437410_c2

noncomputable section

open scoped InnerProductSpace BigOperators
open MeasureTheory Metric

section

variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

def divergence (basis : OrthonormalBasis ι ℝ E) (F : E → E) (x : E) : ℝ :=
  ∑ i, ⟪fderiv ℝ F x (basis i), basis i⟫_ℝ

def flux (A : E → E →L[ℝ] E) (p : E → E) (x : E) : E :=
  ⟪p x, A x (p x)⟫_ℝ • A x x - (2 * ⟪A x x, p x⟫_ℝ) • A x (p x)

def bulk (basis : OrthonormalBasis ι ℝ E) (A : E → E →L[ℝ] E) (p : E → E)
    (x : E) : ℝ :=
  divergence basis (fun z => A z z) x * ⟪p x, A x (p x)⟫_ℝ +
    ⟪p x, fderiv ℝ A x (A x x) (p x)⟫_ℝ -
    2 * ⟪fderiv ℝ (fun z => A z z) x (A x (p x)), p x⟫_ℝ

def correctedFlux (A : E → E →L[ℝ] E) (p : E → E) (u : E → ℝ) (t : ℝ) (x : E) : E :=
  flux A p x + (2 * t * u x) • A x (p x)

def tangent (ν p : E) : E := p - (⟪ν, p⟫_ℝ : ℝ) • ν

def tangentialEnergy (A : E →L[ℝ] E) (ν v : E) : ℝ :=
  ⟪ν, A ν⟫_ℝ * ⟪v, A v⟫_ℝ - ⟪ν, A v⟫_ℝ ^ 2

end

theorem main :
    ∀ {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [Nontrivial E] [CompleteSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (basis : OrthonormalBasis ι ℝ E) (A : E → E →L[ℝ] E)
    (hA : ContDiff ℝ 1 A) (lower upper : ℝ) (hlower : 0 < lower)
    (hAs : ∀ x ∈ closedBall (0 : E) 1, ∀ v w, ⟪A x v, w⟫_ℝ = ⟪v, A x w⟫_ℝ)
    (hEll : ∀ x ∈ closedBall (0 : E) 1, ∀ v : E,
      lower * ‖v‖ ^ 2 ≤ ⟪v, A x v⟫_ℝ ∧ ⟪v, A x v⟫_ℝ ≤ upper * ‖v‖ ^ 2),
    ∃ K : ℝ, 0 < K ∧ ∀ (u : E → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ closedBall (0 : E) 1, divergence basis (fun z => A z (gradient u z)) x = 0) →
      let p := gradient u
      let B := closedBall (0 : E) 1
      let S := sphere (0 : E) 1
      let e : E → ℝ := fun x => ⟪p x, A x (p x)⟫_ℝ
      let b : S → ℝ := fun θ => ⟪(θ : E), A θ (p θ)⟫_ℝ
      let T : S → ℝ := fun θ => tangentialEnergy (A θ) θ (tangent (θ : E) (p θ))
      let q := bulk basis A p
      (∀ θ : S, lower ^ 2 * ‖tangent (θ : E) (p θ)‖ ^ 2 ≤ T θ ∧
        T θ ≤ upper ^ 2 * ‖tangent (θ : E) (p θ)‖ ^ 2) ∧
      (∀ x ∈ B, ‖p x‖ ^ 2 ≤ q x + 2 * K * e x) ∧
      ∀ t : ℝ,
        (∀ x ∈ B, correctedFlux A p u t x =
          e x • A x x - (2 * (⟪x, A x (p x)⟫_ℝ - t * u x)) • A x (p x) ∧
          divergence basis (correctedFlux A p u t) x = q x + 2 * t * e x) ∧
        (∫ θ : S, (T θ + (t * u θ) ^ 2) ∂μ.toSphere) =
          (∫ θ : S, (b θ - t * u θ) ^ 2 ∂μ.toSphere) +
          ∫ x in B, (q x + 2 * t * e x) ∂μ := by
  sorry

end

end OMA.S_mo_437410_c2
