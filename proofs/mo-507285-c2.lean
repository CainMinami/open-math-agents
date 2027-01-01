import OMAStatements.S_mo_507285_c2

open CategoryTheory CategoryTheory.Limits CategoryTheory.Category

namespace Embedding507285

variable {C : Type} [SmallCategory C] {D : Type 1} [Category.{0} D]

private theorem summands [IsIdempotentComplete D] (E : C ⥤ D) [E.Full] [E.Faithful] :
    IsIdempotentComplete C ↔
      ∀ (X : C) (M : D) (i : M ⟶ E.obj X) (p : E.obj X ⟶ M),
        i ≫ p = 𝟙 M → ∃ Y, Nonempty (E.obj Y ≅ M) := by
  constructor
  · intro h X M i p hip
    have he : E.preimage (p ≫ i) ≫ E.preimage (p ≫ i) = E.preimage (p ≫ i) := by
      apply E.map_injective
      rw [E.map_comp, E.map_preimage, assoc, ← assoc i, hip, id_comp]
    obtain ⟨Y, j, q, hj, hq⟩ := IsIdempotentComplete.idempotents_split X _ he
    have a : E.map j ≫ E.map q = 𝟙 _ := by rw [← E.map_comp, hj, E.map_id]
    have b : E.map q ≫ E.map j = p ≫ i := by rw [← E.map_comp, hq, E.map_preimage]
    refine ⟨Y, ⟨⟨E.map j ≫ p, i ≫ E.map q, ?_, ?_⟩⟩⟩
    · rw [assoc, ← assoc p, ← b, assoc, a, comp_id, a]
    · rw [assoc, ← assoc (E.map q), b, assoc, hip, comp_id, hip]
  · intro h
    constructor
    intro X f hf
    obtain ⟨M, i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split (E.obj X)
      (E.map f) (by rw [← E.map_comp, hf])
    obtain ⟨Y, ⟨e⟩⟩ := h X M i p hip
    refine ⟨Y, E.preimage (e.hom ≫ i), E.preimage (p ≫ e.inv), ?_, ?_⟩
    · apply E.map_injective
      rw [E.map_comp, E.map_preimage, E.map_preimage, assoc, ← assoc i, hip,
        id_comp, e.hom_inv_id, E.map_id]
    · apply E.map_injective
      rw [E.map_comp, E.map_preimage, E.map_preimage, assoc, ← assoc e.inv,
        e.inv_hom_id, id_comp, hpi]

variable [Preadditive D]

-- Each retract of P gives a direct summand of the left regular module.
private theorem finiteProjective {P A : D} (i : A ⟶ P) (p : P ⟶ A) (h : i ≫ p = 𝟙 A) :
    Module.Finite (End P)ᵐᵒᵖ (P ⟶ A) ∧ Module.Projective (End P)ᵐᵒᵖ (P ⟶ A) := by
  let j : (P ⟶ A) →ₗ[(End P)ᵐᵒᵖ] (End P)ᵐᵒᵖ :=
    { toFun := fun x => MulOpposite.op (show End P from x ≫ i)
      map_add' := fun x y => by rw [Preadditive.add_comp]; rfl
      map_smul' := fun r x => congrArg (fun z : End P => MulOpposite.op z)
        (assoc r.unop x i) }
  let q : (End P)ᵐᵒᵖ →ₗ[(End P)ᵐᵒᵖ] (P ⟶ A) :=
    { toFun := fun r => r.unop ≫ p
      map_add' := fun r s => Preadditive.add_comp _ _ _ r.unop s.unop p
      map_smul' := fun r s => assoc r.unop s.unop p }
  have hj (x : P ⟶ A) : q (j x) = x := by
    change (x ≫ i) ≫ p = x
    rw [assoc, h, comp_id]
  exact ⟨Module.Finite.of_surjective q (fun x => ⟨j x, hj x⟩),
    Module.Projective.of_split j q (LinearMap.ext hj)⟩

private theorem embed (F : C ⥤ D) [F.Full] [F.Faithful]
    (P : D) (i : ∀ X, F.obj X ⟶ P) (p : ∀ X, P ⟶ F.obj X)
    (h : ∀ X, i X ≫ p X = 𝟙 _) :
    let E := F ⋙ preadditiveCoyonedaObj P
    E.Full ∧ E.Faithful ∧
      ∀ X, Module.Finite (End P)ᵐᵒᵖ (E.obj X) ∧ Module.Projective (End P)ᵐᵒᵖ (E.obj X) := by
  refine ⟨⟨?_⟩, ⟨?_⟩, fun X => finiteProjective (i X) (p X) (h X)⟩
  · intro X Y g
    let L : (P ⟶ F.obj X) →ₗ[(End P)ᵐᵒᵖ] (P ⟶ F.obj Y) := g.hom
    refine ⟨F.preimage (i X ≫ L (p X)), ?_⟩
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    change ∀ x : P ⟶ F.obj X, x ≫ F.map (F.preimage (i X ≫ L (p X))) = L x
    intro x
    rw [F.map_preimage, ← assoc]
    have hl := L.map_smul (MulOpposite.op (show End P from x ≫ i X)) (p X)
    change L ((x ≫ i X) ≫ p X) = (x ≫ i X) ≫ L (p X) at hl
    rw [assoc, h, comp_id] at hl
    exact hl.symm
  · intro X Y f g eq
    have a := congrArg (fun k : (preadditiveCoyonedaObj P).obj (F.obj X) ⟶
      (preadditiveCoyonedaObj P).obj (F.obj Y) => k.hom (p X)) eq
    change p X ≫ F.map f = p X ≫ F.map g at a
    apply F.map_injective
    simpa only [← assoc, h, id_comp] using congrArg (fun k => i X ≫ k) a

end Embedding507285

open Embedding507285

theorem OMA.solution : type_of% @OMA.S_mo_507285_c2.main := by
  classical
  intro C _ _ _
  let F := preadditiveYoneda (C := C)
  have : F.Additive := by
    constructor
    intro X Y f g
    apply NatTrans.ext
    funext Z
    apply AddCommGrpCat.ext
    intro x
    exact Preadditive.comp_add _ _ _ x f g
  let P := ∐ F.obj
  let i : ∀ X, F.obj X ⟶ P := Sigma.ι F.obj
  let p : ∀ X, P ⟶ F.obj X := fun X =>
    Sigma.desc (f := F.obj) (fun Y => if e : Y = X then eqToHom (by rw [e]) else 0)
  have h (X : C) : i X ≫ p X = 𝟙 _ := by simp [i, p]
  let E := F ⋙ preadditiveCoyonedaObj P
  obtain ⟨hf, hg, hp⟩ := embed F P i p h
  exact ⟨(End P)ᵐᵒᵖ, inferInstance, E, inferInstance, hf, hg, hp, summands E⟩
