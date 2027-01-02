import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R1_H2_R1
import Mathlib
open Set Topology
open scoped ContinuousMap unitInterval Topology

theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R1_H2_R1.H1 := by
  intro A B W _ _ _ _ _ _ i j hi hj ⟨ei, _⟩ ⟨ej, _⟩
  have := hi.isEmbedding.t2Space
  have := hi.compactSpace
  have := ei.simplyConnectedSpace
  have := hj.isEmbedding.t2Space
  have := hj.compactSpace
  have := ej.simplyConnectedSpace
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, fun Ψ hΨi hΨj => ?_⟩
  have hsnd a : (Ψ (i a)).2 = 0 := (hΨi.subset ⟨_, ⟨a, rfl⟩, rfl⟩).2
  have hg : Function.Bijective fun a => (Ψ (i a)).1 := by
    refine ⟨fun a b h => hi.injective (Ψ.injective (Prod.ext h (by rw [hsnd, hsnd]))), fun a => ?_⟩
    obtain ⟨_, ⟨b, rfl⟩, hw⟩ := hΨi.superset (show (a, 0) ∈ univ ×ˢ {0} from ⟨trivial, rfl⟩)
    exact ⟨b, congrArg Prod.fst hw⟩
  let h := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hg)
    (continuous_fst.comp (Ψ.continuous.comp hi.continuous))
  refine ⟨Ψ.trans (h.symm.prodCongr (.refl I)),
    fun a => Prod.ext (h.symm_apply_apply a) (hsnd a), ?_⟩
  show Prod.map h.symm id ∘ Ψ '' range j = _
  rw [image_comp, hΨj, prodMap_image_prod, image_univ_of_surjective h.symm.surjective, image_id]
