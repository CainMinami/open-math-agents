import OMAStatements.S_mo_383887_c2
import Mathlib

/-!
Proof of mo-383887-c2. The description of the points is the one proposed by Mamuka Jibladze in the comments of
https://mathoverflow.net/questions/383887 ; the proof is our own.

Idea. Write an object of the gluing as (B, A, a : B ⟶ f_* A). It is the pushout of (B, f^* B) and (0, A) along
(0, f^* B), so an inverse image functor P is determined by its values on the objects (B, f^* B), which give the point
of Y, and on the objects (0, A) = (0, 1) × (f_* A, A), which give the point of X over the open U = P (0, 1); this gives
a fully faithful functor from points to squares. Conversely a square (U, y, x, iso) defines P (B, A, a) as the pushout
of y^* B and x^* A along x^* f^* B = U × y^* B. It has a right adjoint by a direct construction. It is left exact:
W is a category of sheaves, sheafification is left exact and preserves pushouts, so this is checked in presheaves, hence
in sets, where U is empty or a point and the pushout is y^* B or x^* A.
-/

open CategoryTheory Limits
universe v u₁ u₂ u₃
namespace Glue
variable {X : Type u₁} [Category.{v} X] {Y : Type u₂} [Category.{v} Y] {F : Y ⥤ X} {R : X ⥤ Y} (adj : F ⊣ R)

theorem w_left {B B' : Y} {A : X} (l : B ⟶ B') (h : B' ⟶ R.obj A) :
    l ≫ h = adj.unit.app B ≫ R.map ((adj.homEquiv B A).symm (l ≫ h)) := by
  exact ((adj.homEquiv B A).apply_symm_apply (l ≫ h)).symm.trans (adj.homEquiv_unit ..)

def diag : Y ⥤ Comma (𝟭 Y) R where
  obj B := { left := B, right := F.obj B, hom := adj.unit.app B }
  map g := { left := g, right := F.map g, w := adj.unit.naturality g }

def diagAdj : diag adj ⊣ Comma.fst (𝟭 Y) R := Adjunction.mkOfHomEquiv
  { homEquiv := fun B g =>
     { toFun := fun k => k.left
       invFun := fun l => { left := l, right := (adj.homEquiv _ _).symm (l ≫ g.hom), w := w_left adj l g.hom }
       left_inv := fun k => by
        ext
        · rfl
        · have := k.w
          dsimp [diag] at this ⊢
          rw [this, ← adj.homEquiv_unit, Equiv.symm_apply_apply]
       right_inv := fun l => rfl }
    homEquiv_naturality_left_symm := by
      intro B B' g a b
      ext
      · rfl
      · change (adj.homEquiv B g.right).symm ((a ≫ b) ≫ g.hom) =
          F.map a ≫ (adj.homEquiv B' g.right).symm (b ≫ g.hom)
        rw [Category.assoc, adj.homEquiv_naturality_left_symm]
    homEquiv_naturality_right := fun _ _ => rfl }

variable (R) in
noncomputable def jj [HasInitial Y] : X ⥤ Comma (𝟭 Y) R where
  obj A := { left := ⊥_ Y, right := A, hom := initial.to _ }
  map g := { left := 𝟙 _, right := g, w := initialIsInitial.hom_ext _ _ }

variable (R) in
noncomputable def jjAdj [HasInitial Y] : jj R ⊣ Comma.snd (𝟭 Y) R := Adjunction.mkOfHomEquiv
  { homEquiv := fun B g =>
     { toFun := fun k => k.right
       invFun := fun r => { left := initial.to _, right := r, w := initialIsInitial.hom_ext _ _ }
       left_inv := fun k => by
        ext
        · exact initialIsInitial.hom_ext _ _
        · rfl
       right_inv := fun l => rfl }
    homEquiv_naturality_left_symm := by
      intro B B' g a b
      ext
      · exact initialIsInitial.hom_ext _ _
      · rfl
    homEquiv_naturality_right := fun _ _ => rfl }

variable (R) in
def jst : X ⥤ Comma (𝟭 Y) R where
  obj A := { left := R.obj A, right := A, hom := 𝟙 _ }
  map g := { left := R.map g, right := g, w := by simp }

variable (R) in
def sndAdj : Comma.snd (𝟭 Y) R ⊣ jst R := Adjunction.mkOfHomEquiv
  { homEquiv := fun g A =>
     { toFun := fun r => { left := g.hom ≫ R.map r, right := r, w := by simp [jst] }
       invFun := fun k => k.right
       left_inv := fun k => rfl
       right_inv := fun k => by
        ext
        · have := k.w
          dsimp [jst] at this ⊢
          rw [← this]; simp
        · rfl }
    homEquiv_naturality_left_symm := fun _ _ => rfl
    homEquiv_naturality_right := by
      intro g A A' a b
      ext
      · change g.hom ≫ R.map (a ≫ b) = (g.hom ≫ R.map a) ≫ R.map b
        simp
      · rfl }

theorem sndAdj_unit_right (g : Comma (𝟭 Y) R) : ((sndAdj R).unit.app g).right = 𝟙 _ := rfl

include adj in
theorem diag_lex [PreservesFiniteLimits F] : PreservesFiniteLimits (diag adj) :=
  ⟨fun K _ _ => ⟨fun {D} => ⟨fun {c} hc => ⟨by
    haveI := adj.rightAdjoint_preservesLimits
    haveI : PreservesLimitsOfShape K R := inferInstance
    exact Comma.fstSndJointlyReflectLimit (c := (diag adj).mapCone c) hc (isLimitOfPreserves F hc)⟩⟩⟩⟩

/-- transposed structure map -/
def cmp : Comma.fst (𝟭 Y) R ⋙ F ⟶ Comma.snd (𝟭 Y) R where
  app g := (adj.homEquiv g.left g.right).symm g.hom
  naturality g g' k := by
    have : k.left ≫ g'.hom = g.hom ≫ R.map k.right := k.w
    change F.map k.left ≫ (adj.homEquiv g'.left g'.right).symm g'.hom =
      (adj.homEquiv g.left g.right).symm g.hom ≫ k.right
    rw [← adj.homEquiv_naturality_left_symm, ← adj.homEquiv_naturality_right_symm, this]

theorem hom_eq (g : Comma (𝟭 Y) R) : g.hom = adj.unit.app g.left ≫ R.map ((cmp adj).app g) := by
  exact ((adj.homEquiv g.left g.right).apply_symm_apply g.hom).symm.trans (adj.homEquiv_unit ..)

theorem cmp_diag (B : Y) : (cmp adj).app ((diag adj).obj B) = 𝟙 _ := by
  change (adj.homEquiv B (F.obj B)).symm (adj.unit.app B) = 𝟙 _
  rw [Equiv.symm_apply_eq, adj.homEquiv_unit]; simp

variable [HasInitial Y]

noncomputable def dl (B : Y) : (jj R).obj (F.obj B) ⟶ (diag adj).obj B :=
  { left := initial.to _, right := 𝟙 _, w := initialIsInitial.hom_ext _ _ }

def rh (g : Comma (𝟭 Y) R) : (diag adj).obj g.left ⟶ g :=
  { left := 𝟙 _, right := (cmp adj).app g, w := by
      have := hom_eq adj g
      dsimp [diag] at this ⊢
      rw [Category.id_comp]; exact this }

noncomputable def sg (g : Comma (𝟭 Y) R) : (jj R).obj g.right ⟶ g :=
  { left := initial.to _, right := 𝟙 _, w := initialIsInitial.hom_ext _ _ }

theorem isPushout (g : Comma (𝟭 Y) R) :
    IsPushout (dl adj g.left) ((jj R).map ((cmp adj).app g)) (rh adj g) (sg g) := by
  have h1 : ∀ {t} (l : (diag adj).obj g.left ⟶ t), l.left ≫ t.hom = adj.unit.app _ ≫ R.map l.right :=
    fun l => l.w
  refine ⟨⟨?_⟩, ⟨PushoutCocone.IsColimit.mk _ (fun s =>
    { left := s.inl.left, right := s.inr.right, w := ?_ }) ?_ ?_ ?_⟩⟩
  · ext
    · exact initialIsInitial.hom_ext _ _
    · exact (Category.id_comp ((cmp adj).app g)).trans (Category.comp_id ((cmp adj).app g)).symm
  · have h2 : s.inl.right = (cmp adj).app g ≫ s.inr.right :=
      (Category.id_comp s.inl.right).symm.trans (congrArg CommaMorphism.right s.condition)
    exact (h1 s.inl).trans ((congrArg (fun t => adj.unit.app _ ≫ R.map t) h2).trans
      ((congrArg (fun t => adj.unit.app g.left ≫ t) (R.map_comp _ _)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (fun t => t ≫ R.map s.inr.right) (hom_eq adj g).symm))))
  · intro s
    have h2 : s.inl.right = (cmp adj).app g ≫ s.inr.right :=
      (Category.id_comp s.inl.right).symm.trans (congrArg CommaMorphism.right s.condition)
    ext
    · exact Category.id_comp s.inl.left
    · exact h2.symm
  · intro s
    ext
    · exact initialIsInitial.hom_ext _ _
    · exact Category.id_comp s.inr.right
  · intro s m h2 h3
    ext
    · exact (Category.id_comp m.left).symm.trans (congrArg CommaMorphism.left h2)
    · exact (Category.id_comp m.right).symm.trans (congrArg CommaMorphism.right h3)


omit [HasInitial Y] in
/-- A gluing functor has a right adjoint. -/
theorem isLeftAdjoint_of_isPushout {W : Type u₃} [Category.{v} W] {y : Y ⥤ W} {w : X ⥤ W} {yR : W ⥤ Y} {wR : W ⥤ X}
    (ay : y ⊣ yR) (aw : w ⊣ wR) (i : F ⋙ w ⟶ y) (P : Comma (𝟭 Y) R ⥤ W)
    (a : ∀ g : Comma (𝟭 Y) R, y.obj g.left ⟶ P.obj g) (b : ∀ g : Comma (𝟭 Y) R, w.obj g.right ⟶ P.obj g)
    (ha : ∀ {g g' : Comma (𝟭 Y) R} (k : g ⟶ g'), y.map k.left ≫ a g' = a g ≫ P.map k)
    (hb : ∀ {g g' : Comma (𝟭 Y) R} (k : g ⟶ g'), w.map k.right ≫ b g' = b g ≫ P.map k)
    (h : ∀ g : Comma (𝟭 Y) R, IsPushout (i.app g.left) (w.map ((cmp adj).app g)) (a g) (b g)) :
    P.IsLeftAdjoint := by
  -- the structure map of the right adjoint
  let θ : ∀ Z : W, yR.obj Z ⟶ R.obj (wR.obj Z) := fun Z =>
    adj.homEquiv _ _ (aw.homEquiv _ _ (i.app (yR.obj Z) ≫ ay.counit.app Z))
  have key : ∀ (B : Y) (A : X) (c : B ⟶ R.obj A) (Z : W) (k1 : y.obj B ⟶ Z) (k2 : w.obj A ⟶ Z),
      (ay.homEquiv _ _ k1 ≫ θ Z = c ≫ R.map (aw.homEquiv _ _ k2)) ↔
        i.app B ≫ k1 = w.map ((adj.homEquiv _ _).symm c) ≫ k2 := by
    intro B A c Z k1 k2
    have e1 : ay.homEquiv _ _ k1 ≫ θ Z = adj.homEquiv _ _ (aw.homEquiv _ _ (i.app B ≫ k1)) := by
      dsimp only [θ]
      rw [← adj.homEquiv_naturality_left, ← aw.homEquiv_naturality_left]
      congr 2
      have h1 := i.naturality (ay.homEquiv _ _ k1)
      have h2 : y.map (ay.homEquiv _ _ k1) ≫ ay.counit.app Z = k1 := by
        exact (ay.homEquiv_counit ..).symm.trans ((ay.homEquiv _ _).symm_apply_apply k1)
      calc w.map (F.map (ay.homEquiv _ _ k1)) ≫ i.app (yR.obj Z) ≫ ay.counit.app Z
          = (w.map (F.map (ay.homEquiv _ _ k1)) ≫ i.app (yR.obj Z)) ≫ ay.counit.app Z := (Category.assoc _ _ _).symm
        _ = (i.app B ≫ y.map (ay.homEquiv _ _ k1)) ≫ ay.counit.app Z := congrArg (· ≫ ay.counit.app Z) h1
        _ = i.app B ≫ y.map (ay.homEquiv _ _ k1) ≫ ay.counit.app Z := Category.assoc _ _ _
        _ = i.app B ≫ k1 := by rw [h2]
    have e2 : c ≫ R.map (aw.homEquiv _ _ k2) =
        adj.homEquiv _ _ (aw.homEquiv _ _ (w.map ((adj.homEquiv _ _).symm c) ≫ k2)) := by
      rw [aw.homEquiv_naturality_left, adj.homEquiv_naturality_right, Equiv.apply_symm_apply]
    rw [e1, e2]
    exact ((adj.homEquiv _ _).injective.eq_iff).trans ((aw.homEquiv _ _).injective.eq_iff)
  let Gobj : W → Comma (𝟭 Y) R := fun Z => { left := yR.obj Z, right := wR.obj Z, hom := θ Z }
  let e : ∀ (g : Comma (𝟭 Y) R) (Z : W), (P.obj g ⟶ Z) ≃ (g ⟶ Gobj Z) := fun g Z =>
    { toFun := fun k =>
        { left := ay.homEquiv _ _ (a g ≫ k)
          right := aw.homEquiv _ _ (b g ≫ k)
          w := (key g.left g.right g.hom Z (a g ≫ k) (b g ≫ k)).2
            ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ k) (h g).w).trans (Category.assoc _ _ _))) }
      invFun := fun m => (h g).desc ((ay.homEquiv _ _).symm m.left) ((aw.homEquiv _ _).symm m.right)
        ((key g.left g.right g.hom Z _ _).1
          ((congrArg (· ≫ θ Z) ((ay.homEquiv g.left Z).apply_symm_apply m.left)).trans (m.w.trans
            (congrArg (fun t => g.hom ≫ R.map t) ((aw.homEquiv g.right Z).apply_symm_apply m.right).symm))))
      left_inv := fun k => by
        apply (h g).hom_ext
        · exact ((h g).inl_desc _ _ _).trans (Equiv.symm_apply_apply _ _)
        · exact ((h g).inr_desc _ _ _).trans (Equiv.symm_apply_apply _ _)
      right_inv := fun m => by
        ext
        · exact (congrArg (ay.homEquiv g.left Z) ((h g).inl_desc _ _ _)).trans (Equiv.apply_symm_apply _ _)
        · exact (congrArg (aw.homEquiv g.right Z) ((h g).inr_desc _ _ _)).trans (Equiv.apply_symm_apply _ _) }
  refine (Adjunction.adjunctionOfEquivRight (F := P) (G_obj := Gobj) e ?_).isLeftAdjoint
  intro g' g Z k m
  ext
  · change ay.homEquiv _ _ (a g' ≫ P.map k ≫ m) = k.left ≫ ay.homEquiv _ _ (a g ≫ m)
    rw [← ay.homEquiv_naturality_left, reassoc_of% (ha k)]
  · change aw.homEquiv _ _ (b g' ≫ P.map k ≫ m) = k.right ≫ aw.homEquiv _ _ (b g ≫ m)
    rw [← aw.homEquiv_naturality_left, reassoc_of% (hb k)]

end Glue

/-- Type-level step. -/
theorem lex_type {E : Type u₁} [Category.{v} E] [HasFiniteLimits E] {W : Type u₃} [Category.{v} W] [HasFiniteLimits W]
    (T : W ⥤ Type v) [PreservesFiniteLimits T] {A S : E ⥤ W} {U : W} (hU : IsSubterminal U)
    (x : E ⥤ Over U) [PreservesFiniteLimits x] [PreservesFiniteLimits A]
    (i : S ⟶ A) (s : S ⟶ x ⋙ Over.forget U)
    (hi : ∀ g, ∃ q : S.obj g ≅ U ⨯ A.obj g, i.app g = q.hom ≫ prod.snd)
    {Q : E ⥤ Type v} (a : A ⋙ T ⟶ Q) (b : (x ⋙ Over.forget U) ⋙ T ⟶ Q)
    (h : IsPushout (Functor.whiskerRight i T) (Functor.whiskerRight s T) a b) : PreservesFiniteLimits Q := by
  by_cases hne : Nonempty (T.obj U)
  · obtain ⟨t⟩ := hne
    -- `T U` is a singleton
    have hm : Mono (terminal.from U) := hU.mono_terminal_from
    have htop : IsTerminal (T.obj (⊤_ W)) := terminalIsTerminal.isTerminalObj T _
    have hinj : Function.Injective (T.map (terminal.from U)) := (mono_iff_injective _).1 inferInstance
    have hsub : Subsingleton (T.obj U) := ⟨fun p q => hinj (by
      exact ConcreteCategory.congr_hom (htop.hom_ext (↾fun _ : T.obj U => T.map (terminal.from U) p)
        (↾fun _ : T.obj U => T.map (terminal.from U) q)) t)⟩
    have hT : IsTerminal (T.obj U) :=
      IsTerminal.ofUniqueHom (fun Z => ↾fun _ => t) (fun Z m => by ext z; exact Subsingleton.elim _ _)
    have h1 : IsIso (T.map (terminal.from U)) := isIso_of_isTerminal hT htop _
    have h2 : ∀ Z : W, IsIso (T.map (prod.snd : U ⨯ Z ⟶ Z)) := fun Z => by
      have hp : IsPullback (prod.fst : U ⨯ Z ⟶ U) prod.snd (terminal.from U) (terminal.from Z) :=
        IsPullback.of_hasBinaryProduct' U Z
      exact (hp.map T).isIso_snd_of_isIso
    have h3 : IsIso (Functor.whiskerRight i T) := by
      have : ∀ g, IsIso ((Functor.whiskerRight i T).app g) := fun g => by
        obtain ⟨q, hq⟩ := hi g
        have := h2 (A.obj g)
        rw [Functor.whiskerRight_app, hq, T.map_comp]; infer_instance
      exact NatIso.isIso_of_isIso_app _
    have h4 : IsIso b := h.isIso_inr_of_isIso
    have h5 : PreservesFiniteLimits (Over.forget U ⋙ T) := by
      have : PreservesLimitsOfShape (Discrete PEmpty.{1}) (Over.forget U ⋙ T) := by
        have : PreservesLimit (Functor.empty.{0} (Over U)) (Over.forget U ⋙ T) :=
          preservesLimit_of_preserves_limit_cone (Over.mkIdTerminal (X := U)) 
            ((isLimitMapConeEmptyConeEquiv _ _).symm hT)
        exact preservesLimitsOfShape_pempty_of_preservesTerminal _
      exact preservesFiniteLimits_of_preservesTerminal_and_pullbacks _
    have h6 : PreservesFiniteLimits (x ⋙ Over.forget U ⋙ T) := inferInstance
    exact preservesFiniteLimits_of_natIso (F := x ⋙ Over.forget U ⋙ T) (asIso b)
  · have hE : ∀ {Z : W} (_ : Z ⟶ U), IsEmpty (T.obj Z) := fun m => ⟨fun z => hne ⟨T.map m z⟩⟩
    have h3 : IsIso (Functor.whiskerRight s T) := by
      have : ∀ g, IsIso ((Functor.whiskerRight s T).app g) := fun g => by
        have e2 : IsEmpty (T.obj (x.obj g).left) := hE (x.obj g).hom
        have e1 : IsEmpty (T.obj (S.obj g)) := hE (s.app g ≫ (x.obj g).hom)
        rw [isIso_iff_bijective]
        exact ⟨fun p => (e1.false p).elim, fun p => (e2.false p).elim⟩
      exact NatIso.isIso_of_isIso_app _
    have h4 : IsIso a := h.isIso_inl_of_isIso
    exact preservesFiniteLimits_of_natIso (asIso a)

theorem lex_of_isPushout {E : Type u₁} [Category.{v} E] [HasFiniteLimits E] {W : Type u₃} [Category.{v} W]
    [HasFiniteLimits W] {C : Type v} [SmallCategory C] (J : GrothendieckTopology C) (e : W ≌ Sheaf J (Type v))
    {A S P : E ⥤ W} {U : W} (hU : IsSubterminal U)
    (x : E ⥤ Over U) [PreservesFiniteLimits x] [PreservesFiniteLimits A]
    (i : S ⟶ A) (s : S ⟶ x ⋙ Over.forget U)
    (hi : ∀ g, ∃ q : S.obj g ≅ U ⨯ A.obj g, i.app g = q.hom ≫ prod.snd)
    (a : A ⟶ P) (b : x ⋙ Over.forget U ⟶ P) (h : IsPushout i s a b) : PreservesFiniteLimits P := by
  let G : W ⥤ Cᵒᵖ ⥤ Type v := e.functor ⋙ sheafToPresheaf J (Type v)
  let L : (Cᵒᵖ ⥤ Type v) ⥤ W := presheafToSheaf J (Type v) ⋙ e.inverse
  let aGL : L ⊣ G := (sheafificationAdjunction J (Type v)).comp e.symm.toAdjunction
  have : G.Full := inferInstance
  have : G.Faithful := inferInstance
  have : PreservesFiniteLimits L := inferInstance
  have : PreservesColimitsOfSize.{0, 0} L := aGL.leftAdjoint_preservesColimits
  have : PreservesLimitsOfSize.{0, 0} G := aGL.rightAdjoint_preservesLimits
  let ε : G ⋙ L ≅ 𝟭 W := asIso aGL.counit
  let TG := (Functor.whiskeringRight E _ _).obj G
  let TL := (Functor.whiskeringRight E _ _).obj L
  let Q := pushout (TG.map i) (TG.map s)
  have hQ : IsPushout (TG.map i) (TG.map s) (pushout.inl (TG.map i) (TG.map s)) (pushout.inr (TG.map i) (TG.map s)) := IsPushout.of_hasPushout _ _
  have hQlex : PreservesFiniteLimits Q := by
    apply preservesFiniteLimits_of_evaluation
    intro c
    have : PreservesFiniteLimits (G ⋙ (evaluation Cᵒᵖ (Type v)).obj c) := inferInstance
    have := hQ.map ((Functor.whiskeringRight E _ _).obj ((evaluation Cᵒᵖ (Type v)).obj c))
    exact lex_type (G ⋙ (evaluation Cᵒᵖ (Type v)).obj c) hU x i s hi _ _ this
  have hL := hQ.map TL
  let iso : ∀ V : E ⥤ W, V ≅ TL.obj (TG.obj V) := fun V => (Functor.isoWhiskerLeft V ε).symm
  have nat : ∀ {V V' : E ⥤ W} (m : V ⟶ V'), m ≫ (iso V').hom = (iso V).hom ≫ TL.map (TG.map m) := by
    intro V V' m
    ext g
    exact ((asIso aGL.counit).inv.naturality (m.app g))
  have h' : IsPushout i s ((iso _).hom ≫ TL.map (pushout.inl (TG.map i) (TG.map s))) ((iso _).hom ≫ TL.map (pushout.inr (TG.map i) (TG.map s))) := by
    refine IsPushout.of_iso hL (iso _).symm (iso _).symm (iso _).symm (Iso.refl _) ?_ ?_ ?_ ?_
    · rw [Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, ← nat, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    · rw [Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, ← nat, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    · simp
    · simp
  exact preservesFiniteLimits_of_natIso (F := Q ⋙ L) (h'.isoIsPushout _ _ h)


namespace Glue
open OMA.S_mo_383887_c2

section Star
variable {X : Type u₁} [Category.{v} X] {Y : Type u₂} [Category.{v} Y] {R : X ⥤ Y} [HasInitial Y]
  [HasStrictInitialObjects Y] [HasFiniteLimits X] [HasFiniteLimits (Comma (𝟭 Y) R)]
  {W : Type u₃} [Category.{v} W] [HasFiniteLimits W]

theorem isIso_star_map (P : Comma (𝟭 Y) R ⥤ W) [PreservesFiniteLimits P] (O : Comma (𝟭 Y) R) (o : O.left ⟶ ⊥_ Y)
    {g g' : Comma (𝟭 Y) R} (m : g ⟶ g') (hm : IsIso m.right) : IsIso (prod.map (𝟙 (P.obj O)) (P.map m)) := by
  let k : O ⨯ g ⟶ O ⨯ g' := prod.map (𝟙 O) m
  have hsnd : PreservesLimitsOfSize.{0, 0} (Comma.snd (𝟭 Y) R) := (jjAdj R).rightAdjoint_preservesLimits
  have hr : IsIso k.right := by
    have h1 := prodComparison_natural (Comma.snd (𝟭 Y) R) (𝟙 O) m
    have h2 : IsIso ((Comma.snd (𝟭 Y) R).map m) := hm
    have h3 : IsIso ((Comma.snd (𝟭 Y) R).map (prod.map (𝟙 O) m)) := by
      rw [← IsIso.eq_comp_inv] at h1
      rw [h1]; infer_instance
    exact h3
  have hl : IsIso k.left := by
    have i1 : IsIso ((prod.fst : O ⨯ g ⟶ O).left ≫ o) := initialIsInitial.isIso_to _
    have i2 : IsIso ((prod.fst : O ⨯ g' ⟶ O).left ≫ o) := initialIsInitial.isIso_to _
    have i3 : k.left ≫ ((prod.fst : O ⨯ g' ⟶ O).left ≫ o) = (prod.fst : O ⨯ g ⟶ O).left ≫ o :=
      initialIsInitial.strict_hom_ext _ _
    exact IsIso.of_isIso_fac_right i3
  have hk : IsIso k := by
    have : k = (Comma.isoMk (asIso k.left) (asIso k.right) k.w).hom := by ext <;> rfl
    rw [this]; infer_instance
  have h1 := prodComparison_natural P (𝟙 O) m
  rw [P.map_id] at h1
  have h2 : IsIso (P.map (prod.map (𝟙 O) m)) := inferInstanceAs (IsIso (P.map k))
  rw [← IsIso.inv_comp_eq] at h1
  rw [← h1]; infer_instance

end Star

section Main
variable {X : Type u₁} [Category.{v} X] {Y : Type u₂} [Category.{v} Y] (f : GeometricMorphism X Y)
  [HasInitial Y] [HasStrictInitialObjects Y] [HasFiniteLimits X] [HasFiniteLimits Y]
  {W : Type u₃} [Category.{v} W] [HasFiniteLimits W]

theorem cyl_lim : HasFiniteLimits (OpenMappingCylinder f) := by
  have : PreservesLimitsOfSize.{0, 0} f.directImage := f.adj.rightAdjoint_preservesLimits
  infer_instance

variable (P : OpenMappingCylinder f ⥤ W)

theorem openPart_sub [PreservesFiniteLimits P] : IsSubterminal (P.obj (openPart f)) := by
  have := cyl_lim f
  have h1 : IsSubterminal (openPart f) := fun Z a b => by
    ext
    · exact initialIsInitial.strict_hom_ext _ _
    · exact terminalIsTerminal.hom_ext _ _
  have h2 := h1.mono_terminal_from
  have h3 : IsTerminal (P.obj (⊤_ _)) := terminalIsTerminal.isTerminalObj P _
  have h4 : Mono (P.map (terminal.from (openPart f))) := inferInstance
  exact fun Z a b => (cancel_mono (P.map (terminal.from (openPart f)))).1 (h3.hom_ext _ _)

theorem isIso_unit [PreservesFiniteLimits P] (g : OpenMappingCylinder f) :
    IsIso (prod.map (𝟙 (P.obj (openPart f))) (P.map ((sndAdj f.directImage).unit.app g))) := by
  have := cyl_lim f
  exact isIso_star_map P (openPart f) (𝟙 _) _ (inferInstanceAs (IsIso (𝟙 g.right)))

/-- restriction to the open part only depends on the second component -/
noncomputable def kappa [PreservesFiniteLimits P] :
    Comma.snd (𝟭 Y) f.directImage ⋙ jst f.directImage ⋙ P ⋙ Over.star (P.obj (openPart f)) ≅
      P ⋙ Over.star (P.obj (openPart f)) :=
  haveI : IsIso (Functor.whiskerRight (sndAdj f.directImage).unit (P ⋙ Over.star (P.obj (openPart f)))) := by
    have : ∀ g, IsIso ((Functor.whiskerRight (sndAdj f.directImage).unit
        (P ⋙ Over.star (P.obj (openPart f)))).app g) := fun g => by
      have h := isIso_unit f P g
      have : IsIso ((Over.forget _).map ((Functor.whiskerRight (sndAdj f.directImage).unit
        (P ⋙ Over.star (P.obj (openPart f)))).app g)) := h
      exact isIso_of_reflects_iso _ (Over.forget _)
    exact NatIso.isIso_of_isIso_app _
  (asIso (Functor.whiskerRight (sndAdj f.directImage).unit (P ⋙ Over.star (P.obj (openPart f))))).symm

theorem kappa_spec [PreservesFiniteLimits P] (g : OpenMappingCylinder f) :
    prod.map (𝟙 (P.obj (openPart f))) (P.map ((sndAdj f.directImage).unit.app g)) ≫
      ((kappa f P).hom.app g).left = 𝟙 (P.obj (openPart f) ⨯ P.obj g) :=
  congrArg (fun t => Over.Hom.left t) ((kappa f P).inv_hom_id_app g)

/-- `(0, A) ⟶ (0, 1)` -/
noncomputable def jjO (A : X) : (jj f.directImage).obj A ⟶ openPart f :=
  { left := 𝟙 _, right := terminal.from A, w := initialIsInitial.hom_ext _ _ }

/-- `(0, A) ⟶ (f_* A, A)` -/
noncomputable def mu (A : X) : (jj f.directImage).obj A ⟶ (jst f.directImage).obj A :=
  { left := initial.to _, right := 𝟙 _, w := initialIsInitial.hom_ext _ _ }

noncomputable def psi (A : X) :
    P.obj ((jj f.directImage).obj A) ⟶ P.obj (openPart f) ⨯ P.obj ((jst f.directImage).obj A) :=
  prod.lift (P.map (jjO f A)) (P.map (mu f A))

theorem lift_isIso {U Z : W} (hU : IsSubterminal U) (m : Z ⟶ U) : IsIso (prod.lift m (𝟙 Z)) :=
  ⟨prod.snd, prod.lift_snd _ _, by
    ext
    · exact hU _ _
    · rw [Category.assoc, prod.lift_snd, Category.comp_id, Category.id_comp]⟩

theorem lift_map_snd {U V V' Z : W} (a : Z ⟶ U) (b : Z ⟶ V) (n : V ⟶ V') :
    (prod.lift a b ≫ prod.map (𝟙 U) n) ≫ prod.snd = b ≫ n := by
  rw [Category.assoc, prod.map_snd, prod.lift_snd_assoc]

theorem alg1 {U U' V V' V1 V1' : W} (n : V ⟶ V1) (n' : V' ⟶ V1') (t : U ⨯ V1 ⟶ V) (t' : U' ⨯ V1' ⟶ V')
    (tU : U ⟶ U') (tV : V ⟶ V') (t1 : V1 ⟶ V1') (hi : IsIso (prod.map (𝟙 U) n))
    (h : prod.map (𝟙 U) n ≫ t = prod.snd) (h' : prod.map (𝟙 U') n' ≫ t' = prod.snd) (hn : n ≫ t1 = tV ≫ n') :
    t ≫ tV = prod.map tU t1 ≫ t' := by
  rw [← cancel_epi (prod.map (𝟙 U) n), reassoc_of% h, prod.map_map_assoc, hn]
  have h2 : prod.map (𝟙 U ≫ tU) (tV ≫ n') = prod.map tU tV ≫ prod.map (𝟙 U') n' := by
    rw [prod.map_map, Category.id_comp, Category.comp_id]
  rw [h2, Category.assoc, h', prod.map_snd]

omit [HasFiniteLimits W] in
theorem alg2 {P1 P2 Q1 Q2 : W} (p1 : P1 ⟶ P2) (q1 : Q1 ⟶ Q2) (y : P2 ⟶ Q2) (y' : Q2 ⟶ P2) (x : P1 ⟶ Q1) (x' : Q1 ⟶ P1)
    (h : p1 ≫ y = x ≫ q1) (hy : y ≫ y' = 𝟙 _) (hx : x' ≫ x = 𝟙 _) : q1 ≫ y' = x' ≫ p1 := by
  calc q1 ≫ y' = (x' ≫ x) ≫ q1 ≫ y' := by rw [hx, Category.id_comp]
    _ = x' ≫ (x ≫ q1) ≫ y' := by simp only [Category.assoc]
    _ = x' ≫ p1 := by rw [← h, Category.assoc, hy, Category.comp_id]

omit [HasFiniteLimits W] in
theorem alg3 {S S' T T' M M' N N' : W} (j : S ⟶ S') (j' : T ⟶ T') (s : S ⟶ M) (s' : S' ⟶ M') (t : T ⟶ N) (t' : T' ⟶ N')
    (m : M ⟶ M') (n : N ⟶ N') (x : M ⟶ N) (x' : M' ⟶ N') (c : S ⟶ T) (c' : S' ⟶ T') (ht : IsIso t')
    (h1 : j ≫ s' = s ≫ m) (h2 : m ≫ x' = x ≫ n) (h3 : j' ≫ t' = t ≫ n) (h4 : c ≫ t = s ≫ x) (h5 : c' ≫ t' = s' ≫ x') :
    j ≫ c' = c ≫ j' := by
  rw [← cancel_mono t', Category.assoc, Category.assoc, h5, reassoc_of% h1, h2, h3, reassoc_of% h4]

omit [HasFiniteLimits W] in
theorem alg4 {S S' M M' B B' : W} (d : S ⟶ B) (d' : S' ⟶ B') (s : S ⟶ M) (s' : S' ⟶ M') (c : M ⟶ B) (c' : M' ⟶ B')
    (y : B ⟶ B') (x : M ⟶ M') (g : S ⟶ S')
    (h1 : s ≫ c = d) (h2 : s' ≫ c' = d') (h3 : c ≫ y = x ≫ c') (h4 : g ≫ s' = s ≫ x) : d ≫ y = g ≫ d' := by
  rw [← h1, ← h2, Category.assoc, h3, reassoc_of% h4]

omit [HasFiniteLimits W] in
theorem alg5 {A A' B B' G G' H H' : W} (r : A ⟶ G) (r' : A' ⟶ G') (k : G ⟶ G') (kl : A ⟶ A') (kl' : B ⟶ B') (k' : H ⟶ H')
    (s : B ⟶ H) (s' : B' ⟶ H') (y : A ⟶ B) (y' : A' ⟶ B') (t : G ⟶ H) (t' : G' ⟶ H')
    (h1 : r ≫ k = kl ≫ r') (h2 : r' ≫ t' = y' ≫ s') (h3 : kl ≫ y' = y ≫ kl') (h4 : s ≫ k' = kl' ≫ s')
    (h5 : r ≫ t = y ≫ s) : r ≫ k ≫ t' = r ≫ t ≫ k' := by
  rw [reassoc_of% h1, h2, reassoc_of% h3, ← h4, reassoc_of% h5]

omit [HasFiniteLimits W] in
theorem alg6 {S S' A A' B B' G' : W} (d : S ⟶ B) (d' : S' ⟶ B') (y : B ⟶ B') (r' : B' ⟶ G') (j : S ⟶ A) (j' : S' ⟶ A')
    (c : S ⟶ S') (c1 : A ⟶ A') (s' : A' ⟶ G')
    (h1 : d ≫ y = c ≫ d') (h2 : d' ≫ r' = j' ≫ s') (h3 : j ≫ c1 = c ≫ j') : d ≫ y ≫ r' = j ≫ c1 ≫ s' := by
  rw [reassoc_of% h1, h2, reassoc_of% h3]

theorem map_sq {C : Type u₁} [Category.{v} C] (P : C ⥤ W) {a b c d : C} {p : a ⟶ b} {q : b ⟶ d} {r : a ⟶ c} {s : c ⟶ d}
    (h : p ≫ q = r ≫ s) : P.map p ≫ P.map q = P.map r ≫ P.map s :=
  (P.map_comp _ _).symm.trans ((congrArg P.map h).trans (P.map_comp _ _))

instance psi_isIso [PreservesFiniteLimits P] (A : X) : IsIso (psi f P A) := by
  have := cyl_lim f
  have h1 := isIso_star_map P (openPart f) (𝟙 _) (mu f A) (inferInstanceAs (IsIso (𝟙 A)))
  have h2 := lift_isIso (openPart_sub f P) (P.map (jjO f A))
  have : psi f P A = prod.lift (P.map (jjO f A)) (𝟙 _) ≫ prod.map (𝟙 _) (P.map (mu f A)) := by
    simp [psi]
  rw [this]; infer_instance

theorem psi_nat [PreservesFiniteLimits P] {A A' : X} (k : A ⟶ A') :
    P.map ((jj f.directImage).map k) ≫ psi f P A' =
      psi f P A ≫ prod.map (𝟙 _) (P.map ((jst f.directImage).map k)) := by
  have h : (jj f.directImage).map k ≫ mu f A' = mu f A ≫ (jst f.directImage).map k := by
    ext
    · exact initialIsInitial.hom_ext _ _
    · exact (Category.comp_id k).trans (Category.id_comp k).symm
  ext
  · exact openPart_sub f P _ _
  · simp only [psi, Category.assoc, prod.lift_snd, prod.map_snd, prod.lift_snd_assoc]
    rw [← P.map_comp, h, P.map_comp]

/-- The square of a generalized point. -/
noncomputable def ofPoint (P : Points W (OpenMappingCylinder f)) : OpenSquare f W :=
  have := P.property.1
  haveI := P.property.2
  haveI := f.lex
  haveI : PreservesLimitsOfSize.{0, 0} (jst f.directImage) := (sndAdj f.directImage).rightAdjoint_preservesLimits
  { U := P.obj.obj (openPart f)
    isSubterminal := openPart_sub f P.obj
    y := ⟨retraction f ⋙ P.obj, by
      have h1 : PreservesFiniteLimits (retraction f) := diag_lex f.adj
      have h2 : (retraction f).IsLeftAdjoint := (diagAdj f.adj).isLeftAdjoint
      exact ⟨inferInstance, inferInstance⟩⟩
    x := ⟨jst f.directImage ⋙ P.obj ⋙ Over.star _, by
      have h3 : PreservesLimitsOfSize.{0, 0} (Over.star (P.obj.obj (openPart f))) :=
        (Over.forgetAdjStar _).rightAdjoint_preservesLimits
      refine ⟨inferInstance, ?_⟩
      have h2 : (jj f.directImage).IsLeftAdjoint := (jjAdj f.directImage).isLeftAdjoint
      have hff : (Over.forget (P.obj.obj (openPart f))).FullyFaithful :=
        { preimage := fun m => Over.homMk m (openPart_sub f P.obj _ _)
          map_preimage := fun m => rfl
          preimage_map := fun m => by ext; rfl }
      have hpsi : ∀ A, IsIso (psi f P.obj A) := fun A => psi_isIso f P.obj A
      let c' : ∀ A, P.obj.obj ((jj f.directImage).obj A) ≅
          P.obj.obj (openPart f) ⨯ P.obj.obj ((jst f.directImage).obj A) := fun A => asIso (psi f P.obj A)
      let c : jj f.directImage ⋙ P.obj ≅ (jst f.directImage ⋙ P.obj ⋙ Over.star _) ⋙
          Over.forget (P.obj.obj (openPart f)) :=
        NatIso.ofComponents (fun A => c' A) (fun k => psi_nat f P.obj k)
      exact (Adjunction.restrictFullyFaithful (Adjunction.ofIsLeftAdjoint (jj f.directImage ⋙ P.obj))
        (Functor.FullyFaithful.id X) hff (L := jst f.directImage ⋙ P.obj ⋙ Over.star _)
        ((Functor.leftUnitor _).trans c) (Functor.rightUnitor _).symm).isLeftAdjoint⟩
    iso := Functor.isoWhiskerLeft (retraction f) (kappa f P.obj) }

variable (P : Points W (OpenMappingCylinder f))

theorem ofPoint_toY (B : Y) :
    prod.map (𝟙 (P.obj.obj (openPart f))) (P.obj.map ((sndAdj f.directImage).unit.app ((retraction f).obj B))) ≫
      (ofPoint f P).toY B = prod.snd := by
  have := P.property.1
  have h := kappa_spec f P.obj ((retraction f).obj B)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ prod.snd) h).trans (Category.id_comp _))

theorem psi_toY (B : Y) :
    psi f P.obj (f.inverseImage.obj B) ≫ (ofPoint f P).toY B = P.obj.map (dl f.adj B) := by
  have := P.property.1
  have h1 : mu f (f.inverseImage.obj B) =
      dl f.adj B ≫ (sndAdj f.directImage).unit.app ((retraction f).obj B) := by
    ext
    · exact initialIsInitial.hom_ext _ _
    · exact (Category.id_comp _).symm
  have h2 : psi f P.obj (f.inverseImage.obj B) =
      prod.lift (P.obj.map (jjO f _)) (P.obj.map (dl f.adj B)) ≫ prod.map (𝟙 (P.obj.obj (openPart f)))
        (P.obj.map ((sndAdj f.directImage).unit.app ((retraction f).obj B))) := by
    have h3 := P.obj.map_comp (dl f.adj B) ((sndAdj f.directImage).unit.app ((retraction f).obj B))
    rw [← h1] at h3
    ext
    · exact openPart_sub f P.obj _ _
    · rw [psi, prod.lift_snd]
      exact h3.trans (lift_map_snd _ _ _).symm
  rw [h2]
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (ofPoint_toY f P B)).trans (prod.lift_snd _ _))

theorem sq_ext' {p q : OpenSquare f W} {a b : OpenSquare.Hom p q} (h2 : a.onY = b.onY) (h3 : a.onX = b.onX) :
    a = b := by
  have h1 : a.onU = b.onU := q.isSubterminal _ _
  cases a; cases b
  cases h1; cases h2; cases h3
  rfl

theorem sq_ext {p q : OpenSquare f W} {a b : p ⟶ q} (h2 : a.onY = b.onY) (h3 : a.onX = b.onX) : a = b :=
  sq_ext' f h2 h3

theorem isIso_sq {p q : OpenSquare f W} (m : p ⟶ q) (h1 : IsIso m.onU) (h2 : IsIso m.onY) (h3 : IsIso m.onX) :
    IsIso m := by
  let n : q ⟶ p :=
    { onU := inv m.onU
      onY := inv m.onY
      onX := inv m.onX
      comm := fun B => alg2 _ _ _ _ _ _ (m.comm B) (congrArg (fun t => t.app B) (IsIso.hom_inv_id m.onY))
        (congrArg (fun t => t.app (f.inverseImage.obj B)) (IsIso.inv_hom_id m.onX)) }
  exact ⟨n, sq_ext f (IsIso.hom_inv_id m.onY) (IsIso.hom_inv_id m.onX),
    sq_ext f (IsIso.inv_hom_id m.onY) (IsIso.inv_hom_id m.onX)⟩

variable {P} {P' : Points W (OpenMappingCylinder f)}

noncomputable def ofHom (τ : P.obj ⟶ P'.obj) : OpenSquare.Hom (ofPoint f P) (ofPoint f P') where
  onU := τ.app (openPart f)
  onY := Functor.whiskerLeft (retraction f) τ
  onX :=
    { app := fun A => prod.map (τ.app (openPart f)) (τ.app ((jst f.directImage).obj A))
      naturality := fun A A' k => by
        change prod.map (𝟙 _) (P.obj.map ((jst f.directImage).map k)) ≫ prod.map _ _ =
          prod.map _ _ ≫ prod.map (𝟙 _) (P'.obj.map ((jst f.directImage).map k))
        rw [prod.map_map, prod.map_map, τ.naturality, Category.id_comp, Category.comp_id] }
  comm := fun B => by
    have := P.property.1
    have := P'.property.1
    have h := isIso_unit f P.obj ((retraction f).obj B)
    exact alg1 _ _ _ _ _ _ _ h (ofPoint_toY f P B) (ofPoint_toY f P' B) (τ.naturality _)

theorem psi_ofHom (τ : P.obj ⟶ P'.obj) (A : X) :
    psi f P.obj A ≫ prod.map (τ.app (openPart f)) (τ.app ((jst f.directImage).obj A)) =
      τ.app ((jj f.directImage).obj A) ≫ psi f P'.obj A := by
  rw [psi, psi, prod.lift_map, prod.comp_lift, τ.naturality, τ.naturality]

variable (W) in
noncomputable def toSq : Points W (OpenMappingCylinder f) ⥤ OpenSquare f W where
  obj P := ofPoint f P
  map τ := ofHom f τ.hom
  map_id P := sq_ext f rfl (by ext A; exact prod.map_id_id)
  map_comp a b := sq_ext f rfl (by ext A; exact (prod.map_map _ _ _ _).symm)

theorem rh_nat {g g' : OpenMappingCylinder f} (k : g ⟶ g') :
    rh f.adj g ≫ k = (retraction f).map k.left ≫ rh f.adj g' := by
  ext
  · exact (Category.id_comp _).trans (Category.comp_id _).symm
  · exact ((cmp f.adj).naturality k).symm

theorem sg_nat {g g' : OpenMappingCylinder f} (k : g ⟶ g') :
    sg g ≫ k = (jj f.directImage).map k.right ≫ sg g' := by
  ext
  · exact initialIsInitial.hom_ext _ _
  · exact (Category.id_comp _).trans (Category.comp_id _).symm

theorem rh_diag (B : Y) : rh f.adj ((retraction f).obj B) = 𝟙 ((retraction f).obj B) := by
  ext
  · rfl
  · exact cmp_diag f.adj B

theorem sg_jj (A : X) : sg ((jj f.directImage).obj A) = 𝟙 _ := by
  ext
  · exact initialIsInitial.hom_ext _ _
  · rfl

theorem push (P : Points W (OpenMappingCylinder f)) (g : OpenMappingCylinder f) :
    IsPushout (P.obj.map (dl f.adj g.left)) (P.obj.map ((jj f.directImage).map ((cmp f.adj).app g)))
      (P.obj.map (rh f.adj g)) (P.obj.map (sg g)) := by
  have := P.property.2
  have : PreservesColimitsOfSize.{0, 0} P.obj := (Adjunction.ofIsLeftAdjoint P.obj).leftAdjoint_preservesColimits
  exact (isPushout f.adj g).map P.obj

instance toSq_faithful : (toSq f W).Faithful where
  map_injective {P P'} τ τ' h := by
    have := P'.property.1
    have h1 : ∀ B, τ.hom.app ((retraction f).obj B) = τ'.hom.app ((retraction f).obj B) := fun B =>
      congrArg (fun t : ofPoint f P ⟶ ofPoint f P' => t.onY.app B) h
    have h2 : ∀ A, prod.map (τ.hom.app (openPart f)) (τ.hom.app ((jst f.directImage).obj A)) =
        prod.map (τ'.hom.app (openPart f)) (τ'.hom.app ((jst f.directImage).obj A)) := fun A =>
      congrArg (fun t : ofPoint f P ⟶ ofPoint f P' => t.onX.app A) h
    have h3 : ∀ A, τ.hom.app ((jj f.directImage).obj A) = τ'.hom.app ((jj f.directImage).obj A) := fun A => by
      have := psi_isIso f P'.obj A
      rw [← cancel_mono (psi f P'.obj A), ← psi_ofHom, ← psi_ofHom, h2]
    apply ObjectProperty.hom_ext
    ext g
    apply (push f P g).hom_ext
    · rw [τ.hom.naturality, τ'.hom.naturality]
      exact congrArg (· ≫ _) (h1 g.left)
    · rw [τ.hom.naturality, τ'.hom.naturality, h3]

instance toSq_full : (toSq f W).Full where
  map_surjective {P P'} m := by
    have := P.property.1
    have := P'.property.1
    have i1 := fun A => psi_isIso f P.obj A
    have i2 := fun A => psi_isIso f P'.obj A
    let mY : ∀ B, P.obj.obj ((retraction f).obj B) ⟶ P'.obj.obj ((retraction f).obj B) := fun B => m.onY.app B
    let mX : ∀ A, (P.obj.obj (openPart f) ⨯ P.obj.obj ((jst f.directImage).obj A)) ⟶
        (P'.obj.obj (openPart f) ⨯ P'.obj.obj ((jst f.directImage).obj A)) := fun A => m.onX.app A
    obtain ⟨γ, hγ⟩ : ∃ γ : ∀ A, P.obj.obj ((jj f.directImage).obj A) ⟶ P'.obj.obj ((jj f.directImage).obj A),
        ∀ A, γ A ≫ psi f P'.obj A = psi f P.obj A ≫ mX A :=
      ⟨fun A => psi f P.obj A ≫ mX A ≫ inv (psi f P'.obj A), fun A => by
        simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩
    have mYn : ∀ {B B'} (k : B ⟶ B'), P.obj.map ((retraction f).map k) ≫ mY B' =
        mY B ≫ P'.obj.map ((retraction f).map k) := fun k => m.onY.naturality k
    have mXn : ∀ {A A'} (k : A ⟶ A'), prod.map (𝟙 _) (P.obj.map ((jst f.directImage).map k)) ≫ mX A' =
        mX A ≫ prod.map (𝟙 _) (P'.obj.map ((jst f.directImage).map k)) := fun k => m.onX.naturality k
    have γn : ∀ {A A'} (k : A ⟶ A'), P.obj.map ((jj f.directImage).map k) ≫ γ A' =
        γ A ≫ P'.obj.map ((jj f.directImage).map k) := fun {A A'} k =>
      alg3 _ _ _ _ _ _ _ _ _ _ _ _ (i2 A') (psi_nat f P.obj k) (mXn k) (psi_nat f P'.obj k) (hγ A) (hγ A')
    have mc : ∀ B, P.obj.map (dl f.adj B) ≫ mY B = γ (f.inverseImage.obj B) ≫ P'.obj.map (dl f.adj B) := fun B =>
      alg4 _ _ _ _ _ _ _ _ _ (psi_toY f P B) (psi_toY f P' B) (m.comm B) (hγ _)
    have compat : ∀ g : OpenMappingCylinder f, P.obj.map (dl f.adj g.left) ≫ mY g.left ≫ P'.obj.map (rh f.adj g) =
        P.obj.map ((jj f.directImage).map ((cmp f.adj).app g)) ≫ γ g.right ≫ P'.obj.map (sg g) := fun g =>
      alg6 _ _ _ _ _ _ _ _ _ (mc g.left) (push f P' g).w (γn ((cmp f.adj).app g))
    obtain ⟨t, t1, t2⟩ : ∃ t : ∀ g, P.obj.obj g ⟶ P'.obj.obj g,
        (∀ g, P.obj.map (rh f.adj g) ≫ t g = mY g.left ≫ P'.obj.map (rh f.adj g)) ∧
        (∀ g, P.obj.map (sg g) ≫ t g = γ g.right ≫ P'.obj.map (sg g)) :=
      ⟨fun g => (push f P g).desc (mY g.left ≫ P'.obj.map (rh f.adj g)) (γ g.right ≫ P'.obj.map (sg g)) (compat g),
        fun g => (push f P g).inl_desc _ _ _, fun g => (push f P g).inr_desc _ _ _⟩
    let τ : P.obj ⟶ P'.obj :=
      { app := t
        naturality := fun g g' k => by
          apply (push f P g).hom_ext
          · exact alg5 _ _ _ _ _ _ _ _ _ _ _ _ (map_sq P.obj (rh_nat f k)) (t1 g') (mYn k.left)
              (map_sq P'.obj (rh_nat f k)) (t1 g)
          · exact alg5 _ _ _ _ _ _ _ _ _ _ _ _ (map_sq P.obj (sg_nat f k)) (t2 g') (γn k.right)
              (map_sq P'.obj (sg_nat f k)) (t2 g) }
    have t3 : ∀ B, t ((retraction f).obj B) = mY B := fun B => by
      have h := t1 ((retraction f).obj B)
      rw [rh_diag] at h
      exact (Category.id_comp _).symm.trans ((congrArg (· ≫ t _) (P.obj.map_id _).symm).trans
        (h.trans ((congrArg (mY B ≫ ·) (P'.obj.map_id _)).trans (Category.comp_id _))))
    have t4 : ∀ A, t ((jj f.directImage).obj A) = γ A := fun A => by
      have h := t2 ((jj f.directImage).obj A)
      rw [sg_jj] at h
      exact (Category.id_comp _).symm.trans ((congrArg (· ≫ t _) (P.obj.map_id _).symm).trans
        (h.trans ((congrArg (γ A ≫ ·) (P'.obj.map_id _)).trans (Category.comp_id _))))
    refine ⟨ObjectProperty.homMk τ, sq_ext f ?_ ?_⟩
    · ext B; exact t3 B
    · ext A
      have h := psi_ofHom f τ A
      have h5 : τ.app ((jj f.directImage).obj A) = γ A := t4 A
      rw [h5, hγ] at h
      exact (cancel_epi (psi f P.obj A)).1 h

theorem toSq_essSurj {C : Type v} [SmallCategory C] (J : GrothendieckTopology C) (e : W ≌ Sheaf J (Type v))
    (d : OpenSquare f W) : ∃ P : Points W (OpenMappingCylinder f), Nonempty (ofPoint f P ≅ d) := by
  have hcyl := cyl_lim f
  have : PreservesFiniteLimits d.y.obj := d.y.property.1
  have : d.y.obj.IsLeftAdjoint := d.y.property.2
  have : PreservesFiniteLimits d.x.obj := d.x.property.1
  have : d.x.obj.IsLeftAdjoint := d.x.property.2
  have : (Over.forget d.U).IsLeftAdjoint := (Over.forgetAdjStar d.U).isLeftAdjoint
  have : f.inverseImage.IsLeftAdjoint := f.adj.isLeftAdjoint
  have hpo : HasColimitsOfShape WalkingSpan W := by
    have : HasColimitsOfShape WalkingSpan (Sheaf J (Type v)) :=
      hasColimitsOfShape_of_reflective (sheafToPresheaf J (Type v))
    exact Adjunction.hasColimitsOfShape_of_equivalence e.functor
  have hfst : PreservesLimitsOfSize.{0, 0} (Comma.fst (𝟭 Y) f.directImage) := (diagAdj f.adj).rightAdjoint_preservesLimits
  have hsnd : PreservesLimitsOfSize.{0, 0} (Comma.snd (𝟭 Y) f.directImage) :=
    (jjAdj f.directImage).rightAdjoint_preservesLimits
  let w : X ⥤ W := d.x.obj ⋙ Over.forget d.U
  let i : f.inverseImage ⋙ w ⟶ d.y.obj :=
    { app := fun B => d.toY B
      naturality := fun B B' k => by
        have h1 := congrArg (fun t => Over.Hom.left t) (d.iso.hom.naturality k)
        have h2 : (w.map (f.inverseImage.map k)) ≫ (d.iso.hom.app B').left =
          (d.iso.hom.app B).left ≫ prod.map (𝟙 d.U) (d.y.obj.map k) := h1
        have h3 := congrArg (· ≫ (prod.snd : d.U ⨯ d.y.obj.obj B' ⟶ _)) h2
        refine (Category.assoc _ _ _).symm.trans (h3.trans ((Category.assoc _ _ _).trans ?_))
        exact (congrArg ((d.iso.hom.app B).left ≫ ·) (prod.map_snd _ _)).trans (Category.assoc _ _ _).symm }
  let i' : Comma.fst (𝟭 Y) f.directImage ⋙ f.inverseImage ⋙ w ⟶ Comma.fst (𝟭 Y) f.directImage ⋙ d.y.obj :=
    Functor.whiskerLeft _ i
  let s : Comma.fst (𝟭 Y) f.directImage ⋙ f.inverseImage ⋙ w ⟶ (Comma.snd (𝟭 Y) f.directImage ⋙ d.x.obj) ⋙ Over.forget d.U :=
    Functor.whiskerRight (cmp f.adj) w
  let P := pushout i' s
  let a : Comma.fst (𝟭 Y) f.directImage ⋙ d.y.obj ⟶ P := pushout.inl i' s
  let b : (Comma.snd (𝟭 Y) f.directImage ⋙ d.x.obj) ⋙ Over.forget d.U ⟶ P := pushout.inr i' s
  have hP : IsPushout i' s a b := IsPushout.of_hasPushout i' s
  have hPg : ∀ g : OpenMappingCylinder f, IsPushout (d.toY g.left) (w.map ((cmp f.adj).app g)) (a.app g) (b.app g) :=
    fun g => hP.map ((evaluation _ _).obj g)
  have hlex : PreservesFiniteLimits P := lex_of_isPushout J e d.isSubterminal
    (Comma.snd (𝟭 Y) f.directImage ⋙ d.x.obj) i' s
    (fun g => ⟨(Over.forget d.U).mapIso (d.iso.app g.left), rfl⟩) a b hP
  have hla : P.IsLeftAdjoint := isLeftAdjoint_of_isPushout f.adj (Adjunction.ofIsLeftAdjoint d.y.obj)
    (Adjunction.ofIsLeftAdjoint w) i P (fun g => a.app g) (fun g => b.app g) (fun k => a.naturality k)
    (fun k => b.naturality k) hPg
  let Q : Points W (OpenMappingCylinder f) := ⟨P, hlex, hla⟩
  refine ⟨Q, ?_⟩
  have hpsi := fun A => psi_isIso f P A
  -- the comparison maps are isomorphisms
  have ha : ∀ B, IsIso (a.app ((retraction f).obj B)) := fun B => by
    have h1 : IsIso (w.map ((cmp f.adj).app ((retraction f).obj B))) := by
      have h : w.map ((cmp f.adj).app ((retraction f).obj B)) = 𝟙 (w.obj (f.inverseImage.obj B)) :=
        (congrArg w.map (cmp_diag f.adj B)).trans (w.map_id _)
      rw [h]; exact IsIso.id _
    exact (hPg _).isIso_inl_of_isIso h1
  have hb : ∀ A, IsIso (b.app ((jj f.directImage).obj A)) := fun A => by
    have h1 : IsIso (d.toY (⊥_ Y)) := by
      have t1 : IsInitial ((f.inverseImage ⋙ w).obj (⊥_ Y)) := initialIsInitial.isInitialObj (f.inverseImage ⋙ w) _
      have t2 : IsInitial (d.y.obj.obj (⊥_ Y)) := initialIsInitial.isInitialObj d.y.obj _
      exact isIso_of_isInitial t1 t2 _
    exact (hPg ((jj f.directImage).obj A)).isIso_inr_of_isIso h1
  have hU : IsIso (d.x.obj.obj (⊤_ X)).hom := by
    have h1 : IsTerminal (d.x.obj.obj (⊤_ X)) := terminalIsTerminal.isTerminalObj d.x.obj _
    have h2 := isIso_of_isTerminal h1 Over.mkIdTerminal (Over.homMk (d.x.obj.obj (⊤_ X)).hom)
    exact inferInstanceAs (IsIso ((Over.forget d.U).map (Over.homMk (V := Over.mk (𝟙 d.U)) (d.x.obj.obj (⊤_ X)).hom)))
  have hbO : IsIso (b.app (openPart f)) := hb (⊤_ X)
  let le : d.U ⟶ P.obj (openPart f) := inv (d.x.obj.obj (⊤_ X)).hom ≫ b.app (openPart f)
  have hsub := openPart_sub f P
  have hbm : ∀ A, b.app ((jj f.directImage).obj A) ≫ P.map (mu f A) = b.app ((jst f.directImage).obj A) := fun A =>
    (b.naturality (mu f A)).symm.trans ((congrArg (· ≫ b.app ((jst f.directImage).obj A)) (w.map_id A)).trans
      (Category.id_comp _))
  have hbd : ∀ B, b.app ((jj f.directImage).obj (f.inverseImage.obj B)) ≫ P.map (dl f.adj B) =
      b.app ((retraction f).obj B) := fun B =>
    (b.naturality (dl f.adj B)).symm.trans ((congrArg (· ≫ b.app ((retraction f).obj B)) (w.map_id _)).trans
      (Category.id_comp _))
  let mx : ∀ A, w.obj A ⟶ P.obj (openPart f) ⨯ P.obj ((jst f.directImage).obj A) := fun A =>
    b.app ((jj f.directImage).obj A) ≫ psi f P A
  have hmx : ∀ A, mx A ≫ prod.snd = b.app ((jst f.directImage).obj A) := fun A =>
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (prod.lift_snd _ _)).trans (hbm A))
  let m : d ⟶ ofPoint f Q :=
    { onU := le
      onY := Functor.whiskerLeft (retraction f) a
      onX :=
        { app := mx
          naturality := fun A A' k => by
            change w.map k ≫ mx A' = mx A ≫ prod.map (𝟙 _) (P.map ((jst f.directImage).map k))
            ext
            · exact hsub _ _
            · rw [Category.assoc, hmx, Category.assoc, prod.map_snd, reassoc_of% (hmx A)]
              exact b.naturality ((jst f.directImage).map k) }
      comm := fun B => by
        have h1 : mx (f.inverseImage.obj B) ≫ (ofPoint f Q).toY B = b.app ((retraction f).obj B) :=
          (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (psi_toY f Q B)).trans (hbd B))
        have h2 : d.toY B ≫ a.app ((retraction f).obj B) = b.app ((retraction f).obj B) :=
          (hPg ((retraction f).obj B)).w.trans ((congrArg (· ≫ b.app ((retraction f).obj B))
            ((congrArg w.map (cmp_diag f.adj B)).trans (w.map_id _))).trans (Category.id_comp _))
        exact h2.trans h1.symm }
  have m1 : IsIso m.onU := 
    IsIso.comp_isIso' (inferInstanceAs (IsIso (inv (d.x.obj.obj (⊤_ X)).hom))) hbO
  have m2 : IsIso m.onY := by
    have : ∀ B, IsIso (m.onY.app B) := ha
    exact NatIso.isIso_of_isIso_app _
  have m3 : IsIso m.onX := by
    have : ∀ A, IsIso (m.onX.app A) := fun A => by
      have h1 := hb A
      have h2 := hpsi A
      exact inferInstanceAs (IsIso (b.app ((jj f.directImage).obj A) ≫ psi f P A))
    exact NatIso.isIso_of_isIso_app _
  have := isIso_sq f m m1 m2 m3
  exact ⟨(asIso m).symm⟩

end Main

theorem strict_of_equiv {E : Type u₁} [Category.{v} E] {D : Type u₂} [Category.{v} D] (e : E ≌ D) [HasInitial E]
    [HasStrictInitialObjects D] : HasStrictInitialObjects E := by
  refine hasStrictInitialObjects_of_initial_is_strict (fun A k => ?_)
  have : PreservesColimitsOfSize.{0, 0} e.functor := e.toAdjunction.leftAdjoint_preservesColimits
  have h1 : IsInitial (e.functor.obj (⊥_ E)) := initialIsInitial.isInitialObj e.functor _
  have h2 : IsIso (e.functor.map k) := h1.isIso_to _
  exact isIso_of_reflects_iso k e.functor

theorem strict_of_topos (E : Type u₁) [Category.{v} E] [h : IsGrothendieckTopos E] : HasStrictInitialObjects E := by
  obtain ⟨C, _, J, ⟨e⟩⟩ := h.exists_site
  have : FinitaryExtensive (Sheaf J (Type v)) := SheafOfTypes.finitary_extensive
  have : HasStrictInitialObjects (Sheaf J (Type v)) := hasStrictInitialObjects_of_finitaryPreExtensive
  exact strict_of_equiv e

end Glue

open Glue OMA.S_mo_383887_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_383887_c2.main := by
  intro X _ _ Y _ _ f W _ hW
  have := strict_of_topos Y
  obtain ⟨C, _, J, ⟨e⟩⟩ := hW.exists_site
  have : (toSq f W).EssSurj := ⟨fun d => toSq_essSurj f J e d⟩
  have : (toSq f W).IsEquivalence := { }
  exact ⟨(toSq f W).asEquivalence, fun P => by
    have := P.property.1
    exact ⟨⟨Iso.refl _⟩, ⟨Iso.refl _⟩, ⟨kappa f P.obj⟩⟩⟩
