-- corrects: mo-240195
import Mathlib

/-!
# Non-unitary constituents of a tensor product?
https://mathoverflow.net/questions/240195

We ask for an example in the usual strongly continuous, separable group
setting of Hilbert direct integrals. F gives representatives of the sections
in a direct integral realization of the completed tensor product. We require
only the properties needed here: the norm formula, closure under measurable
cutoffs and a countable family total (dense) in almost every fibre.
Intertwining is allowed its own exceptional set for each vector and each
group element. Occurrence means failure of unitarity on more than a null
set, since changing fibres on a null set does not change a direct integral.
For a group representation by complex linear automorphisms, preserving
norms is equivalent to unitarity.
-/

namespace OMA.S_mo_240195_c2

open MeasureTheory UniformSpace
open scoped TensorProduct
open Classical in
theorem main :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : NoncompactSpace G) (_ : TopologicalSpace.SeparableSpace G)
      (H K : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K)
      (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (π : G →* (K ≃ₗᵢ[ℂ] K)),
      (∀ u, Continuous fun g => ρ g u) ∧ (∀ v, Continuous fun g => π g v) ∧
      let L := Completion (H ⊗[ℂ] K)
      ∃ (T : G → L →L[ℂ] L)
        (X : Type) (_ : MeasurableSpace X) (μ : Measure X)
        (E : X → Type) (_ : ∀ x, NormedAddCommGroup (E x))
        (_ : ∀ x, InnerProductSpace ℂ (E x)) (_ : ∀ x, CompleteSpace (E x))
        (σ : ∀ x, G →* (E x ≃L[ℂ] E x))
        (F : L →ₗ[ℂ] (∀ x, E x)),
        (∀ g (u : H ⊗[ℂ] K), T g ↑u = ↑(TensorProduct.congrIsometry (ρ g) (π g) u)) ∧
        (∀ x v, Continuous fun g => σ x g v) ∧
        (∀ z, Integrable (fun x => ‖F z x‖ ^ 2) μ ∧
          (∫ x, ‖F z x‖ ^ 2 ∂μ) = ‖z‖ ^ 2) ∧
        (∀ z s, MeasurableSet s → ∃ w, ∀ᵐ x ∂μ,
          F w x = if x ∈ s then F z x else 0) ∧
        (∃ d : ℕ → L, ∀ᵐ x ∂μ, DenseRange fun n => F (d n) x) ∧
        (∀ g z, ∀ᵐ x ∂μ, F (T g z) x = σ x g (F z x)) ∧
        (∃ᵐ x ∂μ, ∃ g v, ‖σ x g v‖ ≠ ‖v‖) := by
  sorry

end OMA.S_mo_240195_c2
