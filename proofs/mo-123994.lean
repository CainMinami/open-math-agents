import OMAStatements.S_mo_123994

/-
Crux. Both fibers agree after the equality of fiber composites is substituted. Since α is an
equivalence, each A-representation X is isomorphic to α of some object, and the B-coaction of the
composite transports along that isomorphism to a lift L over the forgetful fiber. L agrees with the
composite on the image of α, preserves the unit and tensor coactions, and so comes from a unique
group homomorphism by the granted restriction correspondence.
-/

namespace OMA
open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct
namespace S_mo_123994

universe u v w v' w'

variable {k : Type u} [Field k] {A B : CommHopfAlgCat.{u} k} {U V W Z : FGModuleCat.{u} k}

private theorem intertwines_comp
    {c : U →ₗ[k] U ⊗[k] A} {d : V →ₗ[k] V ⊗[k] A} {e : W →ₗ[k] W ⊗[k] A}
    {f : U ⟶ V} {g : V ⟶ W} (hf : Intertwines c d f) (hg : Intertwines d e g) :
    Intertwines c e (f ≫ g) := by
  dsimp [Intertwines] at hf hg ⊢
  rw [← LinearMap.comp_assoc, hg, LinearMap.comp_assoc, hf, ← LinearMap.comp_assoc,
    ← TensorProduct.map_comp, LinearMap.id_comp]

private theorem intertwines_inv {c : V →ₗ[k] V ⊗[k] A} {d : W →ₗ[k] W ⊗[k] A}
    (e : V ≅ W) (h : Intertwines c d e.hom) : Intertwines d c e.inv :=
  (LinearEquiv.eq_toLinearMap_symm_comp
      (e₁₂ := TensorProduct.congr (FGModuleCat.isoToLinearEquiv e) (.refl k A)) _ _).2
    ((LinearEquiv.comp_toLinearMap_symm_eq (e₁₂ := FGModuleCat.isoToLinearEquiv e) _ _).2 h.symm)

private theorem intertwines_tensor
    {c : U →ₗ[k] U ⊗[k] A} {d : V →ₗ[k] V ⊗[k] A}
    {c' : W →ₗ[k] W ⊗[k] A} {d' : Z →ₗ[k] Z ⊗[k] A}
    {f : U ⟶ W} {g : V ⟶ Z} (hf : Intertwines c c' f) (hg : Intertwines d d' g) :
    Intertwines (tensorCoaction c d) (tensorCoaction c' d') (f ⊗ₘ g) := by
  unfold Intertwines tensorCoaction at *
  change _ ∘ₗ TensorProduct.map f.hom.hom g.hom.hom =
    TensorProduct.map (TensorProduct.map f.hom.hom g.hom.hom) LinearMap.id ∘ₗ _
  rw [LinearMap.comp_assoc, LinearMap.comp_assoc, ← TensorProduct.map_comp, hf, hg,
    TensorProduct.map_comp, ← LinearMap.comp_assoc (TensorProduct.map c d),
    TensorProduct.tensorTensorTensorComm_comp_map, TensorProduct.map_id]
  simp only [← LinearMap.comp_assoc, ← TensorProduct.map_comp, LinearMap.id_comp,
    LinearMap.comp_id]

private theorem coaction_eq_of_intertwines {c : Coaction B V} {d d' : Coaction B W}
    (e : V ≅ W) (h : Intertwines c.map d.map e.hom) (h' : Intertwines c.map d'.map e.hom) :
    d = d' := by
  have := (LinearMap.cancel_right (g := (FGModuleCat.isoToLinearEquiv e).toLinearMap)
    (FGModuleCat.isoToLinearEquiv e).surjective).1 (h.trans h'.symm)
  cases d
  cases d'
  congr

private theorem transport (e : V ≅ W) (c : Coaction B V) :
    ∃ d : Coaction B W, Intertwines c.map d.map e.hom := by
  let E := FGModuleCat.isoToLinearEquiv e
  let T := TensorProduct.map E.toLinearMap (LinearMap.id : B →ₗ[k] B)
  let d := T ∘ₗ c.map ∘ₗ E.symm.toLinearMap
  have hd : d ∘ₗ E.toLinearMap = T ∘ₗ c.map := by
    ext
    simp [d]
  refine ⟨⟨d, ?_, ?_⟩, hd⟩ <;>
    refine (LinearMap.cancel_right (g := E.toLinearMap) E.surjective).1 ?_
  · change (TensorProduct.rid k W).toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id Coalgebra.counit ∘ₗ (d ∘ₗ E.toLinearMap) = E.toLinearMap
    have : (TensorProduct.rid k W).toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id Coalgebra.counit ∘ₗ T =
        E.toLinearMap ∘ₗ (TensorProduct.rid k V).toLinearMap ∘ₗ
          TensorProduct.map LinearMap.id Coalgebra.counit := by
      ext
      simp [T]
    rw [hd]
    exact congr($this ∘ₗ c.map).trans congr(E.toLinearMap ∘ₗ $(c.counit))
  · change (TensorProduct.assoc k W B B).toLinearMap ∘ₗ
        (TensorProduct.map d LinearMap.id ∘ₗ (d ∘ₗ E.toLinearMap)) =
      TensorProduct.map LinearMap.id Coalgebra.comul ∘ₗ (d ∘ₗ E.toLinearMap)
    rw [hd, ← LinearMap.comp_assoc c.map T, ← TensorProduct.map_comp, hd, TensorProduct.map_comp,
      LinearMap.comp_assoc, ← LinearMap.comp_assoc _ _ (TensorProduct.assoc k W B B).toLinearMap,
      ← TensorProduct.map_map_comp_assoc_eq, TensorProduct.map_id, LinearMap.comp_assoc, c.coassoc]
    simp only [T, ← LinearMap.comp_assoc, ← TensorProduct.map_comp, LinearMap.id_comp,
      LinearMap.comp_id]

private theorem lift_ext {C : Type v} [Category.{w} C]
    {F : C ⥤ FGModuleCat.{u} k} {L M : FiberLift B F}
    (h : ∀ X, L.coaction X = M.coaction X) : L = M := by
  cases L
  cases M
  congr
  exact funext h

end S_mo_123994
end OMA

open OMA.S_mo_123994 CategoryTheory MonoidalCategory in
theorem OMA.solution : type_of% @OMA.S_mo_123994.main := by
  intro k _ C D _ _ _ _ _ _ _ _ _ _ _ _ ω ω' _ _ _ _ _ _ _ _ i _
    A B α α' _ _ hα hα' hR b _ _ h hb
  subst h
  let := i.toMonoidal
  let β : FiberLift B (b ⋙ ω') :=
    ⟨fun X => α'.coaction (b.obj X), fun f => α'.naturality (b.map f)⟩
  let e (X : Rep A) := α.functor.objObjPreimageIso X
  let E (X : Rep A) := (fiber A).mapIso (e X)
  let x (X : Rep A) := α.functor.objPreimage X
  choose c hc using fun X => transport (E X) (β.coaction (x X))
  have hβ {x y : C} (g : α.functor.obj x ⟶ α.functor.obj y) :
      Intertwines (β.coaction x).map (β.coaction y).map ((fiber A).map g) :=
    (congrArg (fun f => Intertwines _ _ ((fiber A).map f)) (α.functor.map_preimage g)).mp
      (β.naturality (α.functor.preimage g))
  let L : FiberLift B (fiber A) := ⟨c, fun {X Y} g => by
    rw [show (fiber A).map g = (E X).inv ≫ (fiber A).map ((e X).hom ≫ g ≫ (e Y).inv) ≫ (E Y).hom
      by simp [E]]
    exact intertwines_comp (intertwines_inv _ (hc X)) (intertwines_comp (hβ _) (hc Y))⟩
  have hL (X : C) : L.coaction (α.functor.obj X) = β.coaction X :=
    coaction_eq_of_intertwines (E (α.functor.obj X)) (hc _) (hβ (e _).hom)
  have key (y : C) {S a d}
      (m : S ≅ (b ⋙ ω').obj y) (ha : Intertwines a (α.coaction y).map m.hom)
      (hd : Intertwines d (β.coaction y).map m.hom) (Z : Rep A) (f : S ⟶ Z.V)
      (hf : Intertwines a Z.coaction.map f) : Intertwines d (L.coaction Z).map f := by
    have h := L.naturality (X := α.functor.obj y) (Y := Z)
      ⟨m.inv ≫ f, intertwines_comp (intertwines_inv m ha) hf⟩
    rw [hL] at h
    simpa [fiber] using intertwines_comp hd h
  have h₁ := hb.unit
  have h₂ := hb.tensor
  simp at h₁ h₂
  have ht : L.PreservesRepTensor :=
    ⟨key _ (Functor.Monoidal.εIso _) hα.1
        ((congrArg (Intertwines _ _) h₁).mp (intertwines_comp hα'.1 (α'.naturality _))),
      fun X Y => key (x X ⊗ x Y) (tensorIso (E X).symm (E Y).symm ≪≫ Functor.Monoidal.μIso (b ⋙ ω') _ _)
        (intertwines_comp (intertwines_tensor (e X).inv.2 (e Y).inv.2) (hα.2 _ _))
        (intertwines_comp (intertwines_tensor (intertwines_inv _ (hc X)) (intertwines_inv _ (hc Y)))
          ((congrArg (Intertwines _ _) (h₂ _ _)).mp
            (intertwines_comp (hα'.2 _ _) (α'.naturality _))))⟩
  have hfun : α.functor ⋙ L.functor = b ⋙ α'.functor :=
    congrArg FiberLift.functor (lift_ext (F := b ⋙ ω') (L := ⟨fun X => L.coaction (α.functor.obj X),
      fun f => L.naturality (α.functor.map f)⟩) (M := β) hL)
  obtain ⟨m, hm⟩ := hR.2.2 L.functor ⟨L, rfl, ht⟩
  have hm' : b ⋙ α'.functor = α.functor ⋙ restrict m := by rw [hm, hfun]
  have uniq (n : A ⟶ B) (hn : b ⋙ α'.functor = α.functor ⋙ restrict n) (X : Rep A) :
      corestrict n X.coaction = c X := by
    have h : β.coaction (x X) = corestrict n (α.coaction _) :=
      eq_of_heq (Rep.mk.inj (Functor.congr_obj hn (x X))).2
    refine coaction_eq_of_intertwines (E X) ?_ (hc X)
    exact h ▸ ((restrict n).map (e X).hom).2
  exact ⟨m, hm', fun n hn => hR.2.1 (congrArg FiberLift.functor
    (lift_ext (F := fiber A) fun X => (uniq n hn X).trans (uniq m hm' X).symm))⟩
