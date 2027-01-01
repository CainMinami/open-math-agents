-- corrects: mo-268727
import Mathlib

open Set TopologicalSpace Topology
open scoped Distributions

namespace OMA.S_mo_268727_c2

/-!
MathOverflow 268727 asks about the Mackey duals of real test function spaces.
The topology on each dual is specified explicitly in every continuity assertion.
The target of the universal property is a Hausdorff locally convex real vector space.
-/

/-- Compatibility with the dual pair (X', X) means that the continuous linear
forms on X' are exactly evaluations at elements of X. -/
def Compatible (X : Type) [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    (t : TopologicalSpace (X →L[ℝ] ℝ)) : Prop :=
  letI := t
  IsTopologicalAddGroup (X →L[ℝ] ℝ) ∧ ContinuousSMul ℝ (X →L[ℝ] ℝ) ∧
  LocallyConvexSpace ℝ (X →L[ℝ] ℝ) ∧
  ∀ f : (X →L[ℝ] ℝ) →ₗ[ℝ] ℝ, Continuous[t, inferInstance] f ↔
    ∃ x : X, ∀ T : X →L[ℝ] ℝ, f T = T x

/-- The Mackey topology τ(X', X), the finest compatible locally convex topology.
Lean orders topologies by reverse inclusion of their open sets. -/
noncomputable abbrev mackey (X : Type) [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] :
    TopologicalSpace (X →L[ℝ] ℝ) :=
  sInf {t | Compatible X t}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Open neighborhoods of K, ordered by reverse inclusion. -/
abbrev Neighborhood (K : Compacts E) :=
  ({U : Opens E // (K : Set E) ⊆ (U : Set E)})ᵒᵈ

abbrev tests {K : Compacts E} (U : Neighborhood K) :=
  𝓓((OrderDual.ofDual U).1, ℝ)

abbrev onOpen {K : Compacts E} (U : Neighborhood K) := tests U →L[ℝ] ℝ
abbrev onCompact (K : Compacts E) := 𝓓_{K}(E, ℝ) →L[ℝ] ℝ

/-- Transpose of extension by zero from the smaller open set V to U. -/
noncomputable def transition {K : Compacts E} (U V : Neighborhood K) (_h : U ≤ V) :
    onOpen U →ₗ[ℝ] onOpen V :=
  ((TestFunction.monoCLM ℝ : tests V →L[ℝ] tests U).precomp ℝ).toLinearMap

/-- Transpose of the inclusion of test functions supported in K. -/
noncomputable def restriction {K : Compacts E} (U : Neighborhood K) :
    onOpen U →ₗ[ℝ] onCompact K :=
  ((TestFunction.ofSupportedInCLM ℝ (OrderDual.ofDual U).2 :
    𝓓_{K}(E, ℝ) →L[ℝ] tests U).precomp ℝ).toLinearMap

/-- The restriction maps form a colimit cocone in Hausdorff locally convex spaces. -/
theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (K : Compacts E),
    (∀ (U V : Neighborhood K) (h : U ≤ V),
      Continuous[mackey (tests U), mackey (tests V)] (transition U V h)) ∧
    (∀ U : Neighborhood K, Continuous[mackey (tests U), mackey 𝓓_{K}(E, ℝ)] (restriction U)) ∧
    (∀ (U V : Neighborhood K) (h : U ≤ V) (T : onOpen U),
      restriction V (transition U V h T) = restriction U T) ∧
    ∀ (W : Type) [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [T2Space W]
      [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [LocallyConvexSpace ℝ W]
      (F : ∀ U : Neighborhood K, onOpen U →ₗ[ℝ] W),
    (∀ U, Continuous[mackey (tests U), inferInstance] (F U)) →
    (∀ U V (h : U ≤ V) (T : onOpen U), F V (transition U V h T) = F U T) →
    ∃! L : onCompact K →ₗ[ℝ] W, Continuous[mackey 𝓓_{K}(E, ℝ), inferInstance] L ∧
      ∀ U T, L (restriction U T) = F U T := by sorry

end OMA.S_mo_268727_c2
