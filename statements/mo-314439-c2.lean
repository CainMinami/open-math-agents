-- corrects: mo-314439
import Mathlib

/-!
https://mathoverflow.net/questions/314439

The weight w multiplies tangent norms, so the tensor is w² g. In particular
the weight for φ g is √φ. We use the infimum over C¹ paths, allowing infinite
distance between components. For each fixed smooth positive φ the result
holds at every radius, without any further C² norm restriction. A lower
bound on that norm would not itself be a pointwise lower bound.

ExpGraph describes exp_p(v) by the time-one endpoint of a smooth geodesic
with initial velocity v. We use the metric characterization of geodesics
as locally minimizing constant-speed curves. No global minimizing or
injectivity-radius assumption is made. We compare both exponential images
and show that constant rescaling leaves the exponential map unchanged.
-/

noncomputable section
open Bundle Manifold MeasureTheory Set
open scoped Manifold ContDiff ENNReal

namespace OMA.S_mo_314439_c2

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]

def speed (w : M → ℝ) (γ : ℝ → M) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (w (γ t)) * ‖mfderiv% γ t 1‖ₑ

def distance (w : M → ℝ) (p q : M) : ℝ≥0∞ :=
  ⨅ (γ : ℝ → M) (_ : γ 0 = p ∧ γ 1 = q ∧ CMDiff[Icc 0 1] 1 γ),
    ∫⁻ t in Icc (0 : ℝ) 1, speed (E := E) w γ t

def ball (w : M → ℝ) (p : M) (r : ℝ) : Set M :=
  {q | distance (E := E) w p q < ENNReal.ofReal r}

def ExpGraph (w : M → ℝ) (p : M) (v : TangentSpace 𝓘(ℝ, E) p) (q : M) : Prop :=
  ∃ (γ : ℝ → M) (h : γ 0 = p), γ 1 = q ∧ CMDiff ∞ γ ∧
    (h ▸ (mfderiv% γ 0 1) : TangentSpace 𝓘(ℝ, E) p) = v ∧
    (∀ t ∈ Icc (0 : ℝ) 1, speed (E := E) w γ t = ENNReal.ofReal (w p) * ‖v‖ₑ) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ∃ δ : ℝ, 0 < δ ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
        |s - t| < δ → |u - t| < δ →
        distance (E := E) w (γ s) (γ u) = ENNReal.ofReal |u - s| * speed (E := E) w γ t

theorem main : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
    (φ : M → ℝ), CMDiff ∞ φ → (∀ x, 0 < φ x) →
    let w := fun x => Real.sqrt (φ x)
    ∀ p : M, ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      (∀ q, ENNReal.ofReal A * riemannianEDist 𝓘(ℝ, E) p q ≤ distance (E := E) w p q ∧
        distance (E := E) w p q ≤ ENNReal.ofReal B * riemannianEDist 𝓘(ℝ, E) p q) ∧
      (∀ r : ℝ, 0 < r →
        {q | riemannianEDist 𝓘(ℝ, E) p q < ENNReal.ofReal (r / B)} ⊆ ball (E := E) w p r ∧
        ball (E := E) w p r ⊆ {q | riemannianEDist 𝓘(ℝ, E) p q < ENNReal.ofReal (r / A)}) ∧
      ∀ (v : TangentSpace 𝓘(ℝ, E) p) (q : M),
        (ExpGraph (E := E) w p v q → ENNReal.ofReal A * riemannianEDist 𝓘(ℝ, E) p q ≤
          ENNReal.ofReal (w p) * ‖v‖ₑ) ∧
        (ExpGraph (E := E) (fun _ => 1) p v q → distance (E := E) w p q ≤ ENNReal.ofReal B * ‖v‖ₑ) ∧
        ((∀ x, φ x = φ p) → (ExpGraph (E := E) w p v q ↔ ExpGraph (E := E) (fun _ => 1) p v q)) := by sorry

end OMA.S_mo_314439_c2
