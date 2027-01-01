-- corrects: mo-415306
import Mathlib

namespace OMA.S_mo_415306_c2

open Filter Topology

/-- The dual Banach algebra has separately weak-star continuous multiplication.
We characterize the projection property by invariance under involution and
existence of bounded approximate identities in the norm topology.
The bound may depend on the ideal. -/
theorem main :
    ∀ (𝕜 : Type) [RCLike 𝕜] (A E : Type)
      [NormedCommRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
      [StarRing A] [StarModule 𝕜 A] [ContinuousStar A]
      [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
      (e : A ≃ₗᵢ[𝕜] (E →L[𝕜] 𝕜)),
      let w : A → WeakDual 𝕜 E := fun a => e a
      ∀ (_ : ∀ x : A, Continuous (fun f : WeakDual 𝕜 E => w (x * e.symm f))),
      (∀ I : Ideal A, IsClosed (w '' (I : Set A)) →
        ∃ p : A, p * p = p ∧ star p = p ∧ I = Ideal.span {p}) ↔
      (∀ I : Ideal A, IsClosed (w '' (I : Set A)) →
        (∀ x ∈ I, star x ∈ I) ∧
        ∃ (F : Filter A) (C : ℝ), F.NeBot ∧
          (∀ᶠ u in F, u ∈ I ∧ ‖u‖ ≤ C) ∧
          ∀ x ∈ I, Tendsto (fun u => x * u) F (𝓝 x)) := by sorry

end OMA.S_mo_415306_c2
