import OMAStatements.S_mo_220139

-- Reduction mo-220139.R1 of Equivariant isometric embedding of manifolds in a Hilbert space under a noncompact group action
-- Credit: @adavidzh

namespace OMA.R_mo_220139_R1
open OMA.S_mo_220139
open Bundle Manifold
open scoped ContDiff

/-- First half. -/
def H1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (M : Type) [EMetricSpace M] [SecondCountableTopology M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)] [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)] [IsRiemannianManifold 𝓘(ℝ, E) M] (G : Subgroup (M ≃ᵢ M)), Nonempty E → ¬ compactAction G →
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (ι : M → H) (ρ : G →* (H →L[ℝ] H)),
      IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, H) ∞ ι ∧
      (∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x),
        ‖(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, H) ι x v : H)‖ = ‖v‖) ∧
      ∀ (g : G) (x : M), ι (g.val x) = ρ g (ι x)

/-- Second half. -/
def H2 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (M : Type) [EMetricSpace M] [SecondCountableTopology M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)] [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)] [IsRiemannianManifold 𝓘(ℝ, E) M] (G : Subgroup (M ≃ᵢ M)), ¬ Nonempty E → ¬ compactAction G →
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (ι : M → H) (ρ : G →* (H →L[ℝ] H)),
      IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, H) ∞ ι ∧
      (∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x),
        ‖(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, H) ι x v : H)‖ = ‖v‖) ∧
      ∀ (g : G) (x : M), ι (g.val x) = ρ g (ι x)

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_220139.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro E _inst1 _inst2 _inst3 M _inst5 _inst6 _inst7 _inst8 _inst9 _inst10 _inst11 G
  by_cases hc : Nonempty E
  · exact @h1 E _inst1 _inst2 _inst3 M _inst5 _inst6 _inst7 _inst8 _inst9 _inst10 _inst11 G hc
  · exact @h2 E _inst1 _inst2 _inst3 M _inst5 _inst6 _inst7 _inst8 _inst9 _inst10 _inst11 G hc

end OMA.R_mo_220139_R1
