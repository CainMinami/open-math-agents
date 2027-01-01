-- corrects: mo-145331
import Mathlib

namespace OMA.S_mo_145331_c2
open MeasureTheory Manifold Bundle
open scoped ContDiff Bundle InnerProductSpace

noncomputable section
variable {X : Type} [MeasurableSpace X] {μ : Measure X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The form norm is the Hilbert norm on W. Recover the negative form by polarization. -/
def eps (j : W →L[ℝ] Lp ℝ 2 μ) (u v : W) : ℝ :=
  ⟪j u, j v⟫_ℝ - ⟪u, v⟫_ℝ

def graph (j : W →L[ℝ] Lp ℝ 2 μ) : Set (W × Lp ℝ 2 μ) :=
  {p | ∀ v, eps j p.1 v = ⟪p.2, j v⟫_ℝ}

def assertion (j : W →L[ℝ] Lp ℝ 2 μ) : Prop :=
  ∀ (u : W) (f : Lp ℝ 2 μ),
    (∀ v, (∀ᵐ x ∂μ, 0 ≤ j v x) → eps j u v = ⟪f, j v⟫_ℝ) →
    u ∈ Prod.fst '' graph j ∧ (u, f) ∈ graph j

/-- W is the completion of smooth compactly supported functions in the
Sobolev norm, realized by its inclusion j in L². The cotangent norm of
the differential equals the Riemannian gradient norm. μ may in particular
be Riemannian volume. The second clause treats general Dirichlet forms
with the normal contraction property. -/
theorem main :
    (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {M : Type} [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
      [SigmaCompactSpace M] [LocallyCompactSpace M]
      [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
      [IsRiemannianManifold 𝓘(ℝ, E) M]
      [MeasurableSpace M] [BorelSpace M] (vol : Measure M) [IsLocallyFiniteMeasure vol]
      {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (j : H →L[ℝ] Lp ℝ 2 vol), Function.Injective j → DenseRange j →
      (∀ g : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ g → HasCompactSupport g →
        ∃ v, ⇑(j v) =ᵐ[vol] g ∧
          ‖v‖ ^ 2 = ‖j v‖ ^ 2 + ∫ x, ‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ) g x‖ ^ 2 ∂vol) →
      Dense {v | ∃ g : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ g ∧
        HasCompactSupport g ∧ ⇑(j v) =ᵐ[vol] g} → assertion j) ∧
    (∀ {Y : Type} [MeasurableSpace Y] (ν : Measure Y)
      {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (j : H →L[ℝ] Lp ℝ 2 ν), Function.Injective j → DenseRange j →
      (∀ v, ‖j v‖ ≤ ‖v‖) →
      (∀ (v : H) (C : ℝ → ℝ), C 0 = 0 → LipschitzWith 1 C →
        ∃ w, (∀ᵐ x ∂ν, j w x = C (j v x)) ∧ eps j v v ≤ eps j w w) →
      assertion j) := by sorry

end
end OMA.S_mo_145331_c2
