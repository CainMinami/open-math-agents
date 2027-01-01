-- corrects: mo-437044
import Mathlib

/-!
MathOverflow 437044. A gluing criterion for self-conjugacy.

Fix the given atlas. Its conjugated coordinate domains and overlap identifications
must be realizable by a covering family of holomorphic charts on the original M.
These charts need not belong to the chosen small atlas. The overlap test compares
points in two coordinate domains, so it includes the domains of the transitions.
No involution on M or on the chart indices is required.
-/
namespace OMA.S_mo_437044_c2
open scoped Manifold ContDiff

abbrev V (n : ℕ) := Fin n → ℂ
noncomputable def C (n : ℕ) : V n ≃L[ℝ] V n :=
  ContinuousLinearEquiv.piCongrRight (fun _ => Complex.conjCLE)

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (V n) M]

/-- Holomorphic compatibility with the original atlas in both directions. -/
def Compatible (b : OpenPartialHomeomorph M (V n)) : Prop :=
  ∀ d ∈ atlas (V n) M, ∀ y ∈ b.source, y ∈ d.source →
    DifferentiableAt ℂ (d ∘ b.symm) (b y) ∧
    DifferentiableAt ℂ (b ∘ d.symm) (d y)

/-- The map goes from the conjugate manifold (charts C ∘ a) to M. -/
def SelfConjugate (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (V n) M] : Prop :=
  ∃ f : M ≃ₜ M, ∀ a ∈ atlas (V n) M, ∀ d ∈ atlas (V n) M,
    ∀ x ∈ a.source, f x ∈ d.source →
      DifferentiableAt ℂ (d ∘ f ∘ a.symm ∘ C n) (C n (a x)) ∧
      DifferentiableAt ℂ (C n ∘ a ∘ f.symm ∘ d.symm) (d (f x))

def ConjugateGluing (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (V n) M] : Prop :=
  ∃ b : ↥(atlas (V n) M) → OpenPartialHomeomorph M (V n),
    (∀ i, Compatible (b i)) ∧
    (∀ y : M, ∃ i, y ∈ (b i).source) ∧
    (∀ i z, C n z ∈ (b i).target ↔ z ∈ i.val.target) ∧
    ∀ i j, ∀ z ∈ i.val.target, ∀ w ∈ j.val.target,
      (i.val.symm z = j.val.symm w ↔ (b i).symm (C n z) = (b j).symm (C n w))

theorem main : ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (V n) M] [IsManifold (𝓘(ℂ, V n)) ω M],
    SelfConjugate n M ↔ ConjugateGluing n M := by sorry

end OMA.S_mo_437044_c2
