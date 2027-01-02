-- corrects: mo-310304
import Mathlib

/-!
https://mathoverflow.net/questions/310304

Two sufficient criteria. We use the continuous embedding stated in the question
only at exponent four. On a smooth bounded domain H¹ is the closed graph
completion of smooth restrictions, with the equivalent product max norm.
The second criterion uses a uniform quadratic Taylor bound (as for C¹ functions
with globally Lipschitz derivative).
-/
namespace OMA.S_mo_310304_c2
open MeasureTheory Filter
open scoped ContDiff
noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev μ (Ω : Set Plane) := volume.restrict Ω
abbrev Graph (Ω : Set Plane) :=
  Lp ℝ 2 (μ Ω) × Lp (Plane →L[ℝ] ℝ) 2 (μ Ω)

def H1 (Ω : Set Plane) : Submodule ℝ (Graph Ω) :=
  (Submodule.span ℝ {z : Graph Ω | ∃ φ : Plane → ℝ, ContDiff ℝ ∞ φ ∧
    ⇑z.1 =ᵐ[μ Ω] φ ∧ ⇑z.2 =ᵐ[μ Ω] fderiv ℝ φ}).topologicalClosure

def SmoothBoundary (Ω : Set Plane) : Prop :=
  ∀ x ∈ frontier Ω, ∃ ρ : Plane → ℝ, ContDiff ℝ ∞ ρ ∧ ρ x = 0 ∧
    fderiv ℝ ρ x ≠ 0 ∧ ∀ᶠ y in nhds x, y ∈ Ω ↔ ρ y < 0

theorem main : letI : Fact (1 ≤ (4 : ENNReal)) := ⟨by norm_num⟩; ∀ (Ω : Set Plane), IsOpen Ω → Bornology.IsBounded Ω →
    IsConnected Ω → SmoothBoundary Ω →
    ∀ J : H1 Ω →L[ℝ] Lp ℝ 4 (μ Ω),
    (∀ u, ⇑(J u) =ᵐ[μ Ω] ⇑u.val.1) →
    ∀ (f : ℝ → ℝ) (C : ℝ), 0 ≤ C → Measurable f →
    (∀ t, |f t| ≤ C * (1 + t*t)) →
    ∃ F : H1 Ω → Lp ℝ 2 (μ Ω),
      (∀ u, ⇑(F u) =ᵐ[μ Ω] f ∘ u.val.1) ∧
      ∀ g : ℝ → ℝ, Measurable g → (∀ t, |g t| ≤ C * (1 + |t|)) →
      (∀ t h, |f (t+h) - f t - g t*h| ≤ C * (h*h)) →
      ∀ u, ∃ D : H1 Ω →L[ℝ] Lp ℝ 2 (μ Ω), HasFDerivAt F D u ∧
        ∀ v, ⇑(D v) =ᵐ[μ Ω] fun x => g (u.val.1 x) * v.val.1 x := by sorry

end
end OMA.S_mo_310304_c2
