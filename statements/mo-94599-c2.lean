-- corrects: mo-94599
import Mathlib

/-!
# Bounding one component where the other component of an elliptic system is small

Source: https://mathoverflow.net/questions/94599
Credit: @dzako

The source does not specify any integral estimates. We consider smooth
positive solutions with continuous zero Dirichlet data in positive dimension.
For each solution pair, the sublevel threshold may depend on the pair and
the desired positive bound. The second assertion rules out choosing both
the bound and the threshold uniformly from the domain and equations alone.
-/

namespace OMA.S_mo_94599_c2

open Set Bornology
open scoped ContDiff Laplacian

def Domain {E : Type} [MetricSpace E] (Ω : Set E) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ IsBounded Ω

def Solves {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Ω : Set E) (F G : ℝ → ℝ → ℝ) (u v : E → ℝ) : Prop :=
  ContDiffOn ℝ ∞ u Ω ∧ ContDiffOn ℝ ∞ v Ω ∧
  ContinuousOn u (closure Ω) ∧ ContinuousOn v (closure Ω) ∧
  (∀ x ∈ frontier Ω, u x = 0 ∧ v x = 0) ∧
  ∀ x ∈ Ω, 0 < u x ∧ 0 < v x ∧ -(Δ u) x = F (u x) (v x) ∧ -(Δ v) x = G (u x) (v x)

def Bound {E : Type} (Ω : Set E) (u v : E → ℝ) (ε C : ℝ) : Prop :=
  ∀ x ∈ Ω, u x < ε → v x ≤ C

theorem main :
    (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
      (Ω : Set E) (F G : ℝ → ℝ → ℝ), Domain Ω → ∀ u v, Solves Ω F G u v →
      ∀ C : ℝ, 0 < C → ∃ ε : ℝ, 0 < ε ∧ Bound Ω u v ε C) ∧
    ¬ (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
      (Ω : Set E) (F G : ℝ → ℝ → ℝ), Domain Ω →
      ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ u v, Solves Ω F G u v → Bound Ω u v ε C) := by
  sorry

end OMA.S_mo_94599_c2
