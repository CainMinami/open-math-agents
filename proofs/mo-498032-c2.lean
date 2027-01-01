import OMAStatements.S_mo_498032_c2
import Mathlib

namespace W498032

open CategoryTheory Opposite OMA.S_mo_498032_c2

universe w u

variable {C : Type u} [Category.{w} C] {B : Type w} [Category.{w} B]
  (ι : B ⥤ C) (F : Bᵒᵖ ⥤ Type w)

/-- The comparison map from any presheaf `G` with `β : ι^* G ⟶ F` to `homPresheaf ι F`. -/
def lift (G : Cᵒᵖ ⥤ Type w) (β : ι.op ⋙ G ⟶ F) : G ⟶ homPresheaf ι F where
  app c := TypeCat.ofHom fun x : G.obj c =>
    (Functor.whiskerLeft ι.op ((yonedaEquiv (X := c.unop) (F := G)).symm x) ≫ β :
      ι.op ⋙ yoneda.obj c.unop ⟶ F)
  naturality c c' f := by
    ext x
    change Functor.whiskerLeft ι.op ((yonedaEquiv (X := c'.unop) (F := G)).symm (G.map f x)) ≫ β =
      Functor.whiskerLeft ι.op (yoneda.map f.unop) ≫
        Functor.whiskerLeft ι.op ((yonedaEquiv (X := c.unop) (F := G)).symm x) ≫ β
    rw [yonedaEquiv_symm_map, Functor.whiskerLeft_comp, Category.assoc]

theorem lift_fac (G : Cᵒᵖ ⥤ Type w) (β : ι.op ⋙ G ⟶ F) :
    Functor.whiskerLeft ι.op (lift ι F G β) ≫ counit ι F = β := by
  apply NatTrans.ext
  funext b
  ext x
  change β.app b (G.map (𝟙 (ι.obj b.unop)).op x) = β.app b x
  simp

theorem lift_uniq (G : Cᵒᵖ ⥤ Type w) (β : ι.op ⋙ G ⟶ F) (γ : G ⟶ homPresheaf ι F)
    (h : Functor.whiskerLeft ι.op γ ≫ counit ι F = β) : γ = lift ι F G β := by
  subst h
  apply NatTrans.ext
  funext c
  ext x
  apply NatTrans.ext
  funext b
  ext f
  have key : ∀ f : ι.obj b.unop ⟶ c.unop, (γ.app c x).app b f =
      (γ.app (ι.op.obj b) (G.map f.op x)).app b (𝟙 (ι.obj b.unop)) := by
    intro f
    have n := NatTrans.naturality_apply γ (X := c) (Y := ι.op.obj b) f.op x
    rw [n]
    have e : ∀ θ : ι.op ⋙ yoneda.obj c.unop ⟶ F,
        θ.app b f = θ.app b (𝟙 (ι.obj b.unop) ≫ f) := by
      intro θ
      exact congrArg (fun t : ι.obj b.unop ⟶ c.unop => θ.app b t) (Category.id_comp f).symm
    exact e (γ.app c x)
  exact key f

theorem isKan : (homPresheaf ι F).IsRightKanExtension (counit ι F) :=
  ⟨⟨Limits.IsTerminal.ofUniqueHom
    (fun E => CostructuredArrow.homMk (lift ι F E.left E.hom) (lift_fac ι F E.left E.hom))
    (fun E m => by
      apply CostructuredArrow.hom_ext
      exact lift_uniq ι F E.left E.hom m.left (CostructuredArrow.w m))⟩⟩

theorem compare (G : Cᵒᵖ ⥤ Type w) (α : ι.op ⋙ G ⟶ F) [G.IsRightKanExtension α] (c : C) :
    Function.Bijective (fun x : G.obj (op c) =>
      (Functor.whiskerLeft ι.op (yonedaEquiv.symm x) ≫ α : ι.op ⋙ yoneda.obj c ⟶ F)) := by
  have := isKan ι F
  have hiso : IsIso (lift ι F G α) :=
    (Functor.isRightKanExtension_iff_isIso (lift ι F G α) (counit ι F) α
      (lift_fac ι F G α)).mp inferInstance
  have h2 : IsIso ((lift ι F G α).app (op c)) := inferInstance
  exact (isIso_iff_bijective _).mp h2

theorem limitFormula (c : C) : Set.BijOn
    (fun (η : ι.op ⋙ yoneda.obj c ⟶ F) (j : (CostructuredArrow ι c)ᵒᵖ) =>
      η.app (op j.unop.left) j.unop.hom)
    Set.univ ((CostructuredArrow.proj ι c).op ⋙ F).sections := by
  refine ⟨?_, ?_, ?_⟩
  · intro η _ j j' g
    have n := NatTrans.naturality_apply η g.unop.left.op j.unop.hom
    have e : ι.map g.unop.left ≫ j.unop.hom = j'.unop.hom := CostructuredArrow.w g.unop
    change F.map g.unop.left.op (η.app (op j.unop.left) j.unop.hom) =
      η.app (op j'.unop.left) j'.unop.hom
    rw [← n, ← e]
    rfl
  · intro η _ η' _ h
    apply NatTrans.ext
    funext b
    ext f
    exact congrFun h (op (CostructuredArrow.mk f))
  · intro s hs
    refine ⟨{ app := fun b => TypeCat.ofHom fun f : ι.obj b.unop ⟶ c =>
                (s (op (CostructuredArrow.mk f)) : F.obj b)
              naturality := ?_ }, trivial, ?_⟩
    · intro b b' g
      ext f
      have k := hs (j := op (CostructuredArrow.mk f))
        (j' := op (CostructuredArrow.mk (ι.map g.unop ≫ f)))
        (Quiver.Hom.op (CostructuredArrow.homMk g.unop rfl))
      exact k.symm
    · funext j
      rfl

theorem fullyFaithful [ι.Full] [ι.Faithful] (b : B) : Function.Bijective
    (fun η : ι.op ⋙ yoneda.obj (ι.obj b) ⟶ F => η.app (op b) (𝟙 (ι.obj b))) := by
  constructor
  · intro η η' h
    apply NatTrans.ext
    funext b'
    ext f
    have key : ∀ θ : ι.op ⋙ yoneda.obj (ι.obj b) ⟶ F,
        θ.app b' f = F.map (ι.preimage f).op (θ.app (op b) (𝟙 (ι.obj b))) := by
      intro θ
      have n := NatTrans.naturality_apply θ (ι.preimage f).op (𝟙 (ι.obj b))
      rw [← n]
      change θ.app b' f = θ.app b' (ι.map (ι.preimage f) ≫ 𝟙 (ι.obj b))
      rw [Functor.map_preimage, Category.comp_id]
    exact (key η).trans ((congrArg (fun t => F.map (ι.preimage f).op t) h).trans (key η').symm)
  · intro x
    refine ⟨{ app := fun b' => TypeCat.ofHom fun f : ι.obj b'.unop ⟶ ι.obj b =>
                F.map (ι.preimage f).op x
              naturality := ?_ }, ?_⟩
    · intro b1 b2 g
      ext f
      have e : ι.preimage (ι.map g.unop ≫ f) = g.unop ≫ ι.preimage f :=
        ι.map_injective (by simp)
      change F.map (ι.preimage (ι.map g.unop ≫ f)).op x = F.map g (F.map (ι.preimage f).op x)
      rw [e, op_comp, Functor.map_comp]
      rfl
    · change F.map (ι.preimage (𝟙 (ι.obj b))).op x = x
      simp

end W498032

theorem OMA.solution : type_of% @OMA.S_mo_498032_c2.main := by
  intro C _ B _ ι F
  refine ⟨W498032.isKan ι F, ?_, W498032.limitFormula ι F, ?_⟩
  · intro G α _ c
    exact W498032.compare ι F G α c
  · intro _ _ b
    exact W498032.fullyFaithful ι F b
