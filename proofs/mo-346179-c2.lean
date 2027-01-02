import OMAStatements.S_mo_346179_c2
import Mathlib

namespace W346179

open CategoryTheory MonoidalCategory Limits MonObj

variable {C : Type} [Category.{0} C] [MonoidalCategory C]

lemma isMonHom_one (M : C) [MonObj M] : IsMonHom (η[M]) where
  one_hom := by simp
  mul_hom := by
    rw [MonoidalCategory.tensorHom_def, Category.assoc, MonObj.mul_one]
    simp [unitors_equal]

end W346179

open CategoryTheory MonoidalCategory Limits MonObj W346179 in
theorem OMA.solution : type_of% @OMA.S_mo_346179_c2.main := by
  intro C _ _ _ _ _ _ A A' X Y _ _ _ _ d e h h'
  have := isMonHom_one A
  have := isMonHom_one A'
  refine ⟨⟨inferInstance⟩, inferInstance, inferInstance, ⟨?_⟩, ⟨?_⟩⟩
  · exact (α_ X A A').symm ≪≫ whiskerRightIso h A' ≪≫ rightDistributor _ A'
  · exact whiskerLeftIso Y (β_ A A') ≪≫ (α_ Y A' A).symm ≪≫ whiskerRightIso h' A ≪≫
      rightDistributor _ A ≪≫ biproduct.mapIso (fun _ => β_ A' A)
