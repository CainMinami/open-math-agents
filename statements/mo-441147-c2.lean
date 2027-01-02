-- corrects: mo-441147
import Mathlib

/-!
MathOverflow 441147, Schneider's constraint (24).

At a fixed configuration the ideal reaction covectors are all covectors
annihilating the permitted velocities. The d'Alembert prescription tests
virtual work against these reactions. We characterize the resulting fields
along a motion, and contrast them with differentiation of actual motions.
No assertion about stationarity of the action is needed.
-/
namespace OMA.S_mo_441147_c2
open scoped Manifold ContDiff Matrix

/-- Zero virtual work against every ideal reaction for a velocity graph. -/
def virtual {E V : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℝ V]
    (B : E →ₗ[ℝ] V) (u : E) (w : V) : Prop :=
  ∀ R : (E × V) →ₗ[ℝ] ℝ, (∀ v, R (v, B v) = 0) → R (u, w) = 0

/-- The differential at g of h ↦ (h g⁻¹) • a is u ↦ (u g⁻¹) a,
with the infinitesimal action understood. -/
noncomputable def constraint {E H G V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [Group G] [TopologicalSpace G] [ChartedSpace H G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MulAction G V]
    (g : G) (a : V) : TangentSpace I g →ₗ[ℝ] V :=
  (mfderiv I 𝓘(ℝ, V) (fun h : G => (h * g⁻¹) • a) g).toLinearMap

abbrev M := Matrix (Fin 2) (Fin 2) ℝ
abbrev W := Fin 2 → ℝ

/-- A smooth family for GL₂ acting on column vectors, with inverse h.
The two variations disagree at t = 1 even with fixed initial data. -/
def familyContrast : Prop :=
  ∃ (g h : ℝ → ℝ → M) (y : ℝ → ℝ → W) (a : W),
    (∀ i j, ContDiff ℝ ∞ (fun p : ℝ × ℝ => g p.1 p.2 i j)) ∧
    (∀ i, ContDiff ℝ ∞ (fun p : ℝ × ℝ => y p.1 p.2 i)) ∧
    (∀ s t, g s t * h s t = 1 ∧ h s t * g s t = 1) ∧
    (∀ s, g s 0 = 1 ∧ y s 0 = 0) ∧
    (∀ s t, 0 ≤ t → ∀ i, deriv (fun r => y s r i) t =
      (((Matrix.of fun j k => deriv (fun r => g s r j k) t) * h s t).mulVec a) i) ∧
    (fun i => deriv (fun s => y s 1 i) 0) ≠
      ((Matrix.of fun j k => deriv (fun s => g s 1 j k) 0) * h 0 1).mulVec a

theorem main :
    (∀ (E H G V : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
      [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
      [NormedAddCommGroup V] [NormedSpace ℝ V] [DistribMulAction G V]
      [SMulCommClass G ℝ V] [ContMDiffSMul I 𝓘(ℝ, V) ∞ G V]
      (a : V) (g : ℝ → G) (y : ℝ → V)
      (dg : ∀ t, TangentSpace I (g t)), dg 0 = 0 →
      (∀ t, 0 ≤ t → MDifferentiableAt 𝓘(ℝ, ℝ) I g t ∧
        HasDerivAt y (constraint I (g t) a (mfderiv 𝓘(ℝ, ℝ) I g t 1)) t) →
      (∀ t, 0 ≤ t → virtual (constraint I (g t) a)
        (mfderiv 𝓘(ℝ, ℝ) I g t 1) (deriv y t)) ∧
      (∀ dy : ℝ → V,
        (∀ t, 0 ≤ t → virtual (constraint I (g t) a) (dg t) (dy t)) ↔
        dy 0 = 0 ∧ ∀ t, 0 ≤ t → dy t = constraint I (g t) a (dg t))) ∧
    familyContrast := by sorry
end OMA.S_mo_441147_c2
