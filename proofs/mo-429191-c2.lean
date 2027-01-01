import OMAStatements.S_mo_429191_c2

open CategoryTheory

namespace SieveProof

variable {C : Type 1} [Category.{1} C] [LocallySmall.{0} C] {X : C}

private def fromSub (P : Subfunctor (shrinkYoneda.{0}.obj X)) : Sieve X where
  arrows := fun {Y} f => shrinkYonedaObjObjEquiv.symm f ∈ P.obj (Opposite.op Y)
  downward_closed := by
    intro Y Z f hf g
    change shrinkYonedaObjObjEquiv.symm (g ≫ f) ∈ P.obj (Opposite.op Z)
    rw [shrinkYonedaObjObjEquiv_symm_comp]
    exact P.map g.op hf

private noncomputable def correspondence (X : C) :
    Sieve X ≃ Subfunctor (shrinkYoneda.{0}.obj X) where
  toFun := Sieve.shrinkFunctor
  invFun := fromSub
  left_inv := by
    intro S
    apply Sieve.ext
    intro Y f
    change S (shrinkYonedaObjObjEquiv.{0} (Y := Opposite.op Y)
      (shrinkYonedaObjObjEquiv.symm f)) ↔ S f
    rw [Equiv.apply_symm_apply]
  right_inv := by
    intro P
    apply Subfunctor.ext
    funext Y
    apply Set.ext
    intro f
    change shrinkYonedaObjObjEquiv.symm (shrinkYonedaObjObjEquiv f) ∈ P.obj Y ↔ f ∈ P.obj Y
    rw [Equiv.symm_apply_apply]

-- 在所有小类型的子集构成的偏序中，取单点集生成的主下集。
private def point (a : Type) : Sieve (⊤ : Set (Type)) where
  arrows := fun {Y} _ => Y ⊆ {a}
  downward_closed := by
    intro Y Z f hf g
    exact Set.Subset.trans (leOfHom g) hf

private theorem point_injective : Function.Injective point := by
  intro a b h
  let f : ({a} : Set (Type)) ⟶ ⊤ := homOfLE le_top
  have ha : point a f := Set.Subset.rfl
  rw [h] at ha
  exact (show ({a} : Set (Type)) ⊆ {b} from ha) (Set.mem_singleton a)

end SieveProof

open SieveProof

theorem OMA.solution : type_of% @OMA.S_mo_429191_c2.main := by
  constructor
  · intro D cat loc Y
    let e := (correspondence Y).trans (Subfunctor.orderIsoSubobject _).toEquiv
    exact ⟨inferInstance, small_map e.symm, ⟨e⟩⟩
  · let loc : LocallySmall.{0} (Set (Type)) := ⟨fun _ _ => inferInstance⟩
    refine ⟨Set (Type), inferInstance, inferInstance, ⊤, ?_⟩
    intro h
    exact not_small_type.{0,0} (small_of_injective point_injective)
