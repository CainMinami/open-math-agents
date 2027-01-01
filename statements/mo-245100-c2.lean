-- corrects: mo-245100
import Mathlib

/-!
# Polar topologies and the Mackey–Arens theorem
https://mathoverflow.net/questions/245100

Real dual pairs are represented by a separating subspace F of the algebraic dual.
Inside the product ℝ^E the induced topology on F is exactly σ(F,E).
Compatibility means that the given topology lies between the weak and Mackey
topologies. The lower bound is continuity of all evaluations from F. The upper
bound says that every zero neighbourhood contains the polar of a weakly compact
disk in F. The second conclusion recovers the original topology using precisely
the polars of equicontinuous sets, and gives weak compactness of neighbourhood
polars (Alaoglu–Bourbaki).
-/
namespace OMA.S_mo_245100_c2
open Topology

variable {E : Type} [AddCommGroup E] [Module ℝ E]

def polar (K : Set (E → ℝ)) : Set E :=
  {x | ∀ f ∈ K, |f x| ≤ 1}

def dualPolar (F : Submodule ℝ (E →ₗ[ℝ] ℝ)) (U : Set E) : Set (E → ℝ) :=
  {f | (∃ g ∈ F, ⇑g = f) ∧ ∀ x ∈ U, |f x| ≤ 1}

theorem main : ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    (F : Submodule ℝ (E →ₗ[ℝ] ℝ))
    (hsep : ∀ x : E, x ≠ 0 → ∃ f ∈ F, f x ≠ 0),
    ((∀ f : E →ₗ[ℝ] ℝ, Continuous f ↔ f ∈ F) ↔
      (∀ f ∈ F, Continuous f) ∧
      ∀ U ∈ 𝓝 (0 : E), ∃ K : Set (E → ℝ), K.Nonempty ∧ AbsConvex ℝ K ∧
        IsCompact K ∧ (∀ f ∈ K, ∃ g ∈ F, ⇑g = f) ∧ polar K ⊆ U) ∧
    ((∀ f : E →ₗ[ℝ] ℝ, Continuous f ↔ f ∈ F) →
      (∀ U ∈ 𝓝 (0 : E), IsCompact (dualPolar F U)) ∧
      (𝓝 (0 : E)).HasBasis (fun U : Set E => U ∈ 𝓝 (0 : E))
        (fun U => polar (dualPolar F U))) := by sorry
end OMA.S_mo_245100_c2
