import OMAStatements.S_mo_247808_c2

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OMA.S_mo_247808_c2

namespace EtaleTransport
noncomputable section

variable {M : Model} {x y z : Point M}


/- 在连通概形上构造几何路径。先把带指定提升的覆盖组成余滤范畴。 -/
section Paths

variable {B A D : Scheme.{0}}

lemma sectionOpen (f : D ⟶ A) [Etale f] (s : A ⟶ D) (hs : s ≫ f = 𝟙 _) :
    IsOpenImmersion s := by
  have : MorphismProperty.HasOfPostcompProperty (@IsOpenImmersion : MorphismProperty Scheme.{0})
      @Etale := MorphismProperty.hasOfPostcompProperty_iff_le_diagonal.mpr
        fun _ _ _ _ => inferInstanceAs (IsOpenImmersion (pullback.diagonal _))
  have h : IsOpenImmersion (s ≫ f) := by rw [hs]; infer_instance
  exact MorphismProperty.of_postcomp @IsOpenImmersion (W' := @Etale) s f ‹Etale f› h

lemma finiteFiber {L : Type} [Field L] (x : Spec (.of L) ⟶ B) (V : FEt B) :
    Finite ((fiber x).obj V) := by
  have := V.fin
  have := V.et
  let q := pullback.snd V.p x
  let s (t : (fiber x).obj V) : Spec (.of L) ⟶ pullback V.p x :=
    pullback.lift t.val (𝟙 _) (t.property.trans (Category.id_comp x).symm)
  have hq (t) : s t ≫ q = 𝟙 _ := pullback.lift_snd _ _ _
  let e (t) : q ⁻¹' {default} := ⟨s t default, Subsingleton.elim _ _⟩
  have : Finite (q ⁻¹' {default} : Set _) := (q.finite_preimage_singleton default).to_subtype
  apply Finite.of_injective e
  intro t u h
  have htu : s t default = s u default := congrArg Subtype.val h
  have := sectionOpen q (s u) (hq u)
  have sub : Set.range (s t) ⊆ Set.range (s u) := by
    rintro _ ⟨w, rfl⟩
    rw [Subsingleton.elim w default, htu]
    exact Set.mem_range_self _
  let b := IsOpenImmersion.lift (s u) (s t) sub
  have hb : b ≫ s u = s t := IsOpenImmersion.lift_fac _ _ _
  have he : b = 𝟙 _ := by
    have hh := congrArg (fun l => l ≫ q) hb
    simpa only [Category.assoc, hq, Category.comp_id] using hh
  rw [he, Category.id_comp] at hb
  apply Subtype.ext
  have hh := congrArg (fun l => l ≫ pullback.fst V.p x) hb.symm
  simpa only [s, pullback.lift_fst] using hh

lemma pointedCofiltered (x : A ⟶ B) : IsCofilteredOrEmpty (fiber x).Elements where
  cone_objs := by
    rintro ⟨V, t⟩ ⟨W, u⟩
    have := V.fin
    have := V.et
    have := W.fin
    have := W.et
    let P : FEt B := ⟨pullback V.p W.p, pullback.fst V.p W.p ≫ V.p,
      inferInstance, inferInstance⟩
    let r : (fiber x).obj P := ⟨pullback.lift t.val u.val (t.property.trans u.property.symm),
      by change _ ≫ pullback.fst _ _ ≫ _ = _; rw [← Category.assoc, pullback.lift_fst, t.property]⟩
    let f : P ⟶ V := ⟨pullback.fst V.p W.p, rfl⟩
    let g : P ⟶ W := ⟨pullback.snd V.p W.p, pullback.condition.symm⟩
    exact ⟨⟨P, r⟩, ⟨f, Subtype.ext (pullback.lift_fst _ _ _)⟩,
      ⟨g, Subtype.ext (pullback.lift_snd _ _ _)⟩, trivial⟩
  cone_maps := by
    rintro ⟨V, t⟩ ⟨W, u⟩ ⟨f, hf⟩ ⟨g, hg⟩
    have := V.fin
    have := V.et
    have := W.fin
    have := W.et
    let d := pullback.diagonal W.p
    let r : V.Y ⟶ pullback W.p W.p :=
      pullback.lift f.val g.val (f.property.trans g.property.symm)
    have h : t.val ≫ r = u.val ≫ d := by
      apply pullback.hom_ext
      · simp only [Category.assoc, r, d, pullback.lift_fst, pullback.diagonal_fst, Category.comp_id]
        exact congrArg Subtype.val hf
      · simp only [Category.assoc, r, d, pullback.lift_snd, pullback.diagonal_snd, Category.comp_id]
        exact congrArg Subtype.val hg
    let P : FEt B := ⟨pullback r d, pullback.fst r d ≫ V.p, inferInstance, inferInstance⟩
    let z : (fiber x).obj P := ⟨pullback.lift t.val u.val h, by
      change _ ≫ pullback.fst r d ≫ V.p = _
      rw [← Category.assoc, pullback.lift_fst, t.property]⟩
    let i : P ⟶ V := ⟨pullback.fst r d, rfl⟩
    refine ⟨⟨P, z⟩, ⟨i, Subtype.ext (pullback.lift_fst _ _ _)⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    change pullback.fst r d ≫ f.val = pullback.fst r d ≫ g.val
    have he := pullback.condition (f := r) (g := d)
    have h₁ := congrArg (fun l => l ≫ pullback.fst W.p W.p) he
    have h₂ := congrArg (fun l => l ≫ pullback.snd W.p W.p) he
    simp only [Category.assoc, r, d, pullback.lift_fst, pullback.lift_snd,
      pullback.diagonal_fst, pullback.diagonal_snd, Category.comp_id] at h₁ h₂
    exact h₁.trans h₂.symm


/- 两点间先构造自然变换。带 x 点的有限 étale 覆盖像开闭，故也有 y 点。
在所有此类覆盖的 y 纤维上取相容族。 -/
lemma pathMap (x y : Point M) : Nonempty (geometric x ⟶ geometric y) := by
  have hc : ConnectedSpace (Xbar M) := M.connected.geometrically_connectedSpace
    (base M) (forgetK M) (overK M) (.of_hasPullback _ _)
  have := y.closed
  let F := CategoryOfElements.π (geometric x) ⋙ geometric y
  have : IsCofilteredOrEmpty (geometric x).Elements := pointedCofiltered x.pt
  have : ∀ j, Finite (F.obj j) := fun j => finiteFiber y.pt j.fst
  have : ∀ j, Nonempty (F.obj j) := by
    rintro ⟨V, t⟩
    have := V.fin
    have := V.et
    have h : IsClopen (Set.range V.p) :=
      ⟨V.p.isClosedMap.isClosed_range, V.p.isOpenMap.isOpen_range⟩
    have hr := h.eq_univ ⟨_, Set.mem_range_self (f := V.p) (t.val default)⟩
    obtain ⟨z, hz⟩ := (show y.pt default ∈ Set.range V.p by rw [hr]; trivial)
    obtain ⟨l, hl, _⟩ := Scheme.exists_fac_of_etale_of_isSepClosed V.p y.pt z hz
    exact ⟨⟨l, hl⟩⟩
  obtain ⟨u, hu⟩ := nonempty_sections_of_finite_cofiltered_system F
  refine ⟨{ app := fun V => TypeCat.ofHom (fun t => u ⟨V, t⟩)
            naturality := ?_ }⟩
  intro V W f
  apply ConcreteCategory.hom_ext
  intro t
  let g : (geometric x).elementsMk V t ⟶
      (geometric x).elementsMk W ((geometric x).map f t) := ⟨f, rfl⟩
  exact (hu g).symm

/- 两个不同的提升构成一个落在对角线补集中的点。此补集仍是有限
étale 覆盖，所以自然变换不可能把这两个提升合并。 -/
lemma pathMapInjective (α : geometric x ⟶ geometric y) (V : FEt (Xbar M)) :
    Function.Injective (α.app V) := by
  intro t u h
  by_contra hne
  have := V.fin
  have := V.et
  let d := pullback.diagonal V.p
  let U : (pullback V.p V.p).Opens :=
    ⟨(Set.range d)ᶜ, d.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  let r : Spec (.of x.Ω) ⟶ pullback V.p V.p :=
    pullback.lift t.val u.val (t.property.trans u.property.symm)
  have hr : Set.range r ⊆ Set.range U.ι := by
    rw [U.range_ι]
    rintro _ ⟨w, rfl⟩ hm
    have hd : Set.range r ⊆ Set.range d := by
      rintro _ ⟨w', rfl⟩
      rw [Subsingleton.elim w' w]
      exact hm
    let b := IsOpenImmersion.lift d r hd
    have hb : b ≫ d = r := IsOpenImmersion.lift_fac _ _ _
    have h₁ := congrArg (fun l => l ≫ pullback.fst V.p V.p) hb
    have h₂ := congrArg (fun l => l ≫ pullback.snd V.p V.p) hb
    simp only [Category.assoc, d, r, pullback.diagonal_fst, pullback.diagonal_snd,
      pullback.lift_fst, pullback.lift_snd, Category.comp_id] at h₁ h₂
    exact hne (Subtype.ext (h₁.symm.trans h₂))
  have : IsClosedImmersion U.ι := IsClosedImmersion.of_isPreimmersion _ (by
    rw [U.range_ι]
    exact (IsOpenImmersion.isOpen_range d).isClosed_compl)
  let W : FEt (Xbar M) := ⟨U.toScheme, U.ι ≫ pullback.fst V.p V.p ≫ V.p,
    inferInstance, inferInstance⟩
  let f : W ⟶ V := ⟨U.ι ≫ pullback.fst V.p V.p, Category.assoc _ _ _⟩
  let g : W ⟶ V := ⟨U.ι ≫ pullback.snd V.p V.p, by
    change _ = U.ι ≫ pullback.fst V.p V.p ≫ V.p
    rw [Category.assoc, pullback.condition]⟩
  let l := IsOpenImmersion.lift U.ι r hr
  have hl : l ≫ U.ι = r := IsOpenImmersion.lift_fac _ _ _
  have hf : l ≫ f.val = t.val := by
    change l ≫ U.ι ≫ pullback.fst V.p V.p = _
    rw [← Category.assoc, hl]
    exact pullback.lift_fst _ _ _
  have hg : l ≫ g.val = u.val := by
    change l ≫ U.ι ≫ pullback.snd V.p V.p = _
    rw [← Category.assoc, hl]
    exact pullback.lift_snd _ _ _
  let w : (geometric x).obj W := ⟨l, by
    change l ≫ W.p = _
    erw [← f.property, ← Category.assoc, hf, t.property]⟩
  let a := α.app W w
  have he : (geometric y).map f a = (geometric y).map g a :=
    (α.naturality_apply f w).symm.trans ((congrArg (α.app V) (Subtype.ext hf)).trans
      (h.trans ((congrArg (α.app V) (Subtype.ext hg)).symm.trans (α.naturality_apply g w))))
  have eq : (a.val ≫ U.ι) ≫ pullback.fst V.p V.p = (a.val ≫ U.ι) ≫ pullback.snd V.p V.p := by
    erw [Category.assoc, Category.assoc]
    exact congrArg Subtype.val he
  have hd : (a.val ≫ U.ι) ≫ pullback.fst V.p V.p ≫ d = a.val ≫ U.ι := by
    apply pullback.hom_ext
    · simp only [Category.assoc, d, pullback.diagonal_fst, Category.comp_id]
    · simpa only [Category.assoc, d, pullback.diagonal_snd, Category.comp_id] using eq
  have mem : (a.val ≫ U.ι) default ∈ Set.range U.ι := ⟨a.val default, rfl⟩
  rw [U.range_ι] at mem
  apply (show (a.val ≫ U.ι) default ∉ Set.range d from mem)
  exact ⟨((a.val ≫ U.ι) ≫ pullback.fst V.p V.p) default,
    congrArg (fun l => l default) ((Category.assoc _ _ d).trans hd)⟩

lemma pathsExist (x y : Point M) : Nonempty (EtPath x y) := by
  obtain ⟨α⟩ := pathMap x y
  obtain ⟨β⟩ := pathMap y x
  have : ∀ V, IsIso (α.app V) := by
    intro V
    have := finiteFiber y.pt V
    have hi := pathMapInjective α V
    have hj := pathMapInjective β V
    have hs := Finite.surjective_of_injective (hi.comp hj)
    exact (isIso_iff_bijective _).mpr ⟨hi, Function.Surjective.of_comp hs⟩
  have := NatIso.isIso_of_isIso_app α
  exact ⟨asIso α⟩

end Paths


/- 先在普通 K 点上给出作用，再经拉回的泛性质把它移到算术纤维上。 -/
section RationalAction

variable (a : Rational M)

abbrev atA := fiber (base M ≫ a.a)

lemma pointFst : (abar a).pt ≫ forgetK M = base M ≫ a.a := pullback.lift_fst _ _ _

def dropPullback : arithmetic (abar a) ⟶ atA a where
  app V := TypeCat.ofHom fun t => ⟨t.val ≫ pullback.fst V.p (forgetK M), by
    erw [Category.assoc, pullback.condition, ← Category.assoc]
    exact (congrArg (fun l => l ≫ forgetK M) t.property).trans (pointFst a)⟩
  naturality V W h := by
    apply ConcreteCategory.hom_ext
    intro t
    apply Subtype.ext
    change (t.val ≫ ((change (forgetK M)).map h).val) ≫ pullback.fst W.p (forgetK M) =
      (t.val ≫ pullback.fst V.p (forgetK M)) ≫ h.val
    dsimp only [change]
    erw [Category.assoc, pullback.lift_fst, Category.assoc]

lemma dropBijective (V : FEt M.X) : Function.Bijective ((dropPullback a).app V) := by
  constructor
  · intro u v h
    apply Subtype.ext
    apply pullback.hom_ext
    · exact congrArg Subtype.val h
    · exact u.property.trans v.property.symm
  · intro t
    let l := pullback.lift t.val (abar a).pt (t.property.trans (pointFst a).symm)
    refine ⟨⟨l, pullback.lift_snd _ _ _⟩, ?_⟩
    apply Subtype.ext
    exact pullback.lift_fst _ _ _

def fiberIdentification : arithmetic (abar a) ≅ atA a :=
  have : ∀ V, IsIso ((dropPullback a).app V) :=
    fun V => (isIso_iff_bijective _).mpr (dropBijective a V)
  have := NatIso.isIso_of_isIso_app (dropPullback a)
  asIso (dropPullback a)

lemma specBase (g : GalK M) : specAut g ≫ base M = base M := by
  unfold specAut base
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  ext t
  exact g.commutes t

lemma specMul (g h : GalK M) : specAut (g * h) = specAut g ≫ specAut h := by
  unfold specAut
  rw [← Spec.map_comp]
  rfl

lemma specOne : specAut (1 : GalK M) = 𝟙 _ := Spec.map_id _

def act (g : GalK M) : atA a ⟶ atA a where
  app V := TypeCat.ofHom fun t => ⟨specAut g ≫ t.val, by
    erw [Category.assoc, t.property, ← Category.assoc, specBase]⟩
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro t
    apply Subtype.ext
    exact (Category.assoc _ _ _).symm

lemma actOne : act a 1 = 𝟙 _ := by
  apply NatTrans.ext
  funext V
  apply ConcreteCategory.hom_ext
  intro t
  apply Subtype.ext
  change specAut (1 : GalK M) ≫ t.val = t.val
  rw [specOne, Category.id_comp]

lemma actMul (g h : GalK M) : act a (g * h) = act a h ≫ act a g := by
  apply NatTrans.ext
  funext V
  apply ConcreteCategory.hom_ext
  intro t
  apply Subtype.ext
  change specAut (g * h) ≫ t.val = specAut g ≫ specAut h ≫ t.val
  rw [specMul, Category.assoc]

def pointAction : GalK M →* Aut (atA a) where
  toFun g := ⟨act a g, act a (g⁻¹), by rw [← actMul, inv_mul_cancel, actOne],
    by rw [← actMul, mul_inv_cancel, actOne]⟩
  map_one' := Aut.ext (actOne a)
  map_mul' g h := Aut.ext (actMul a g h)

def induced : GalK M →* PiX (abar a) :=
  (Aut.autMulEquivOfIso (fiberIdentification a).symm).toMonoidHom.comp (pointAction a)

lemma inducedAction (g : GalK M) (V : FEt M.X) (t : (arithmetic (abar a)).obj V) :
    ((induced a g).hom.app V t).val ≫ pullback.fst V.p (forgetK M) =
      specAut g ≫ t.val ≫ pullback.fst V.p (forgetK M) := by
  let e := fiberIdentification a
  have h := ConcreteCategory.congr_hom (e.app V).inv_hom_id
    ((act a g).app V (e.hom.app V t))
  exact congrArg Subtype.val h


/- Krull 拓扑下，每个标量的稳定子都是开子群。因而 K 点的稳定子
是闭的。轨道在有限纤维中，所以该作用局部常值。 -/
lemma evaluationLC (v : M.K) : IsLocallyConstant (fun g : GalK M => g v) := by
  have := M.sep
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro g
  let H := MulAction.stabilizer (GalK M) v
  refine ⟨(fun h => g⁻¹ * h) ⁻¹' (H : Set (GalK M)),
    (stabilizer_isOpen_of_isIntegral (K := M.k) v).preimage
      (continuous_const.mul continuous_id), ?_, ?_⟩
  · change g⁻¹ * g ∈ H
    rw [inv_mul_cancel]
    exact H.one_mem
  · intro h hh
    change g.symm (h v) = v at hh
    exact g.symm_apply_eq.mp hh

lemma closedPoint {Y : Scheme.{0}} (t : Spec (.of M.K) ⟶ Y) (g : GalK M) :
    IsClosed {h : GalK M | specAut h ≫ t = specAut g ≫ t} := by
  obtain ⟨R, i, hi, ht, _⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (x := t default) (U := ⊤) (by simp)
  have sub : Set.range t ⊆ Set.range i := by
    rintro _ ⟨w, rfl⟩
    rw [Subsingleton.elim w default]
    exact ht
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (IsOpenImmersion.lift i t sub)
  have ht' : Spec.map φ ≫ i = t := by rw [hφ]; exact IsOpenImmersion.lift_fac _ _ _
  have he : {h : GalK M | specAut h ≫ t = specAut g ≫ t} =
      ⋂ r : R, {h : GalK M | h (φ r) = g (φ r)} := by
    ext h
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [← ht', ← Category.assoc, ← Category.assoc, cancel_mono]
    unfold specAut
    rw [← Spec.map_comp, ← Spec.map_comp, Spec.map_injective.eq_iff]
    constructor
    · exact fun e r => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e) r
    · intro e
      ext r
      exact e r
  rw [he]
  exact isClosed_iInter fun r => (evaluationLC (M := M) (φ r)).isClosed_fiber _

lemma finiteLC {B : Type} [Finite B] (f : GalK M → B)
    (hf : ∀ g, IsClosed {h | f h = f g}) : IsLocallyConstant f := by
  have hc (b : B) : IsClosed {h | f h = b} := by
    by_cases hb : b ∈ Set.range f
    · obtain ⟨g, rfl⟩ := hb
      exact hf g
    · rw [show {h | f h = b} = ∅ from Set.eq_empty_of_forall_notMem
        (fun h hh => hb ⟨h, hh⟩)]
      exact isClosed_empty
  intro U
  apply isClosed_compl_iff.mp
  have he : (f ⁻¹' U)ᶜ = ⋃ b ∈ Uᶜ, {h | f h = b} := by ext h; simp
  rw [he]
  exact (Set.toFinite _).isClosed_biUnion fun b _ => hc b

lemma inducedFrom : FromRational a (induced a) := by
  refine ⟨?_, inducedAction a⟩
  intro V t
  have : Finite ((arithmetic (abar a)).obj V) :=
    finiteFiber (abar a).pt ((change (forgetK M)).obj V)
  apply finiteLC
  intro g
  let l := t.val ≫ pullback.fst V.p (forgetK M)
  have he : {h | (induced a h).hom.app V t = (induced a g).hom.app V t} =
      {h | specAut h ≫ l = specAut g ≫ l} := by
    ext h
    simp only [Set.mem_ofPred_eq]
    rw [← (dropBijective a V).1.eq_iff]
    constructor
    · intro eq
      exact (inducedAction a h V t).symm.trans
        ((congrArg Subtype.val eq).trans (inducedAction a g V t))
    · intro eq
      apply Subtype.ext
      exact (inducedAction a h V t).trans (eq.trans (inducedAction a g V t).symm)
  rw [he]
  exact closedPoint l g

lemma uniqueInduced (s : GalK M →* PiX (abar a)) (hs : FromRational a s) :
    s = induced a := by
  apply MonoidHom.ext
  intro g
  apply Aut.ext
  apply NatTrans.ext
  funext V
  apply ConcreteCategory.hom_ext
  intro t
  apply (dropBijective a V).1
  apply Subtype.ext
  exact (hs.2 g V t).trans (inducedAction a g V t).symm

end RationalAction

lemma fixed (γ : EtPath x y) (V : groundCover M) (v : (groundFiber M).obj V) :
    (imagePath γ).hom.app ((change M.p).obj V) (basePoint x V v) = basePoint y V v := by
  let U := trivialCover (Xbar M)
  let tx : (geometric x).obj U := ⟨x.pt, Category.comp_id _⟩
  let ty : (geometric y).obj U := ⟨y.pt, Category.comp_id _⟩
  have h : γ.hom.app U tx = ty := by
    apply Subtype.ext
    have hx := (γ.hom.app U tx).property
    change (γ.hom.app U tx).val ≫ 𝟙 _ = y.pt at hx
    rw [Category.comp_id] at hx
    exact hx
  have hn := ConcreteCategory.congr_hom (γ.hom.naturality (constantSection V v)) tx
  exact hn.trans (congrArg (fun t => (geometric y).map (constantSection V v) t) h)

lemma projection (E : HomotopySequence M) (γ : EtPath x y) (u : PiX x) :
    E.pr y (conjugate γ u) = E.pr x u := by
  apply (E.restriction _ _ _).mpr
  intro V v
  let W := (change M.p).obj V
  change (imagePath γ).hom.app W (u.hom.app W
    ((imagePath γ.symm).hom.app W (basePoint y V v))) = _
  dsimp only [W]
  rw [fixed, (E.restriction x u _).mp rfl V v, fixed]

/- 在 ā 处，常值截面经两次投影恰好给回原来的 K 点。 -/
lemma evalBase (a : Rational M) (V : groundCover M) (v : (groundFiber M).obj V) :
    (basePoint (abar a) V v).val ≫
      pullback.fst ((change M.p).obj V).p (forgetK M) ≫ pullback.fst V.p M.p = v.val := by
  change ((abar a).pt ≫ (constantSection V v).val) ≫ _ ≫ _ = _
  erw [Category.assoc]
  have h : (constantSection V v).val ≫
      pullback.fst ((change M.p).obj V).p (forgetK M) ≫ pullback.fst V.p M.p =
      overK M ≫ v.val := by
    erw [← Category.assoc]
    dsimp only [constantSection]
    erw [pullback.lift_fst, pullback.lift_fst]
  erw [h, ← Category.assoc]
  have ha : (abar a).pt ≫ overK M = 𝟙 (Spec (.of M.K)) := pullback.lift_snd _ _ _
  erw [ha, Category.id_comp]

lemma rationalSplits (E : HomotopySequence M) (a : Rational M)
    (s : GalK M →* PiX (abar a)) (hs : FromRational a s) : IsSplitting E s := by
  refine ⟨hs.1, fun g => (E.restriction _ _ _).mpr ?_⟩
  intro V v
  let W := (change M.p).obj V
  let t := basePoint (abar a) V v
  let u := (s g).hom.app W t
  let w := basePoint (abar a) V (galoisAction g v)
  change u = w
  apply Subtype.ext
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · let f := pullback.fst W.p (forgetK M)
      let b := pullback.fst V.p M.p
      have val (v' : (groundFiber M).obj V) :
          ((basePoint (abar a) V v').val ≫ f) ≫ b = v'.val :=
        (Category.assoc _ f b).trans (evalBase a V v')
      have h₁ := congrArg (fun l => l ≫ b) (hs.2 g W t)
      have h₂ := Category.assoc (specAut g) (t.val ≫ f) b
      have h₃ := congrArg (fun l => specAut g ≫ l) (val v)
      exact h₁.trans (h₂.trans (h₃.trans (val (galoisAction g v)).symm))
    · have h (r : (arithmetic (abar a)).obj W) :
          (r.val ≫ pullback.fst W.p (forgetK M)) ≫ W.p = (abar a).pt ≫ forgetK M := by
        erw [Category.assoc, pullback.condition, ← Category.assoc]
        exact congrArg (fun f => f ≫ forgetK M) r.property
      exact (h u).trans (h w).symm
  · exact u.property.trans w.property.symm

lemma transported (E : HomotopySequence M) (γ : EtPath x y)
    {s : GalK M →* PiX x} (hs : IsSplitting E s) : IsSplitting E (transport γ s) := by
  refine ⟨?_, fun g => (projection E γ (s g)).trans (hs.2 g)⟩
  intro V t
  exact (hs.1 V ((imagePath γ).inv.app V t)).comp ((imagePath γ).hom.app V)

lemma transConj (γ : EtPath x y) (δ : EtPath y z) (u : PiX x) :
    conjugate (γ ≪≫ δ) u = conjugate δ (conjugate γ u) := by
  apply Aut.ext
  change ((imagePath δ).inv ≫ (imagePath γ).inv) ≫ u.hom ≫
      (imagePath γ).hom ≫ (imagePath δ).hom =
    (imagePath δ).inv ≫ ((imagePath γ).inv ≫ u.hom ≫ (imagePath γ).hom) ≫ (imagePath δ).hom
  simp only [Category.assoc]

lemma reflConj (u : PiX x) : conjugate (x := x) (y := x) (Iso.refl _) u = u := by
  apply Aut.ext
  change 𝟙 (arithmetic x) ≫ u.hom ≫ 𝟙 (arithmetic x) = u.hom
  simp

lemma loopConj (l : GeoPi x) (u : PiX x) :
    conjugate (x := x) (y := x) l u = inclusion x l * u * (inclusion x l)⁻¹ := by
  apply Aut.ext
  change (imagePath l).inv ≫ u.hom ≫ (imagePath l).hom =
    (imagePath l).inv ≫ (u.hom ≫ (imagePath l).hom)
  rfl

lemma transTransport (γ : EtPath x y) (δ : EtPath y z) (s : GalK M →* PiX x) :
    transport (γ ≪≫ δ) s = transport δ (transport γ s) := by
  apply MonoidHom.ext
  intro g
  exact transConj γ δ (s g)

lemma reflTransport (s : GalK M →* PiX x) :
    transport (x := x) (y := x) (Iso.refl _) s = s := by
  apply MonoidHom.ext
  intro g
  exact reflConj (s g)

lemma orbit (γ : EtPath x y) (s : GalK M →* PiX x) (t : GalK M →* PiX y) :
    (∃ δ : EtPath x y, t = transport δ s) ↔ GeometricConjugate (transport γ s) t := by
  constructor
  · rintro ⟨δ, rfl⟩
    let l : GeoPi y := γ.symm ≪≫ δ
    refine ⟨l, fun g => ?_⟩
    have eq : γ ≪≫ l = δ := by simp [l]
    rw [← loopConj]
    exact (congrArg (fun p : EtPath x y => conjugate p (s g)) eq.symm).trans
      (transConj γ l (s g))
  · rintro ⟨l, hl⟩
    refine ⟨γ ≪≫ l, MonoidHom.ext fun g => ?_⟩
    rw [hl, ← loopConj]
    exact (transConj γ l (s g)).symm

lemma geoRefl (s : GalK M →* PiX x) : GeometricConjugate s s :=
  ⟨1, by intro g; simp⟩

lemma geoSymm {s t : GalK M →* PiX x} (h : GeometricConjugate s t) :
    GeometricConjugate t s := by
  obtain ⟨l, hl⟩ := h
  exact ⟨l⁻¹, fun g => by simp [hl g, mul_assoc]⟩

lemma geoTrans {s t r : GalK M →* PiX x} (h : GeometricConjugate s t)
    (h' : GeometricConjugate t r) : GeometricConjugate s r := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨m, hm⟩ := h'
  exact ⟨m * l, fun g => by simp [hm g, hl g, mul_assoc]⟩

variable {E : HomotopySequence M}

lemma sameClass (s t : Splitting E x) :
    classOf s = classOf t ↔ GeometricConjugate s.val t.val := by
  constructor
  · intro h
    let P : Classes E x → Prop := Quot.lift
      (fun u : Splitting E x => GeometricConjugate s.val u.val)
      (fun _ _ h' => propext ⟨fun a => geoTrans a h', fun a => geoTrans a (geoSymm h')⟩)
    have hs : P (classOf s) := geoRefl s.val
    rw [h] at hs
    exact hs
  · exact fun h => Quot.sound h

/- 正合性把投影为单位元的算术环路识别为几何环路。 -/
lemma geoTransport (E : HomotopySequence M) (γ : EtPath x y)
    {s t : GalK M →* PiX x} (h : GeometricConjugate s t) :
    GeometricConjugate (transport γ s) (transport γ t) := by
  obtain ⟨l, hl⟩ := h
  have hker : inclusion x l ∈ (E.pr x).ker := by
    rw [← E.exactness x]
    exact ⟨l, rfl⟩
  have hr : conjugate γ (inclusion x l) ∈ (inclusion y).range := by
    rw [E.exactness y, MonoidHom.mem_ker, projection]
    exact hker
  obtain ⟨k, hk⟩ := hr
  refine ⟨k, fun g => ?_⟩
  change conjugate γ (t g) = _ * conjugate γ (s g) * _
  rw [hl, map_mul, map_mul, map_inv, hk]

def move (γ : EtPath x y) (s : Splitting E x) : Splitting E y :=
  ⟨transport γ s.val, transported E γ s.property⟩

def onClasses (E : HomotopySequence M) (γ : EtPath x y) : Classes E x → Classes E y :=
  Quot.lift (fun s : Splitting E x => classOf (move γ s))
    (fun s t h => (sameClass (move γ s) (move γ t)).mpr (geoTransport E γ h))

lemma independent (γ δ : EtPath x y) (c : Classes E x) :
    onClasses E γ c = onClasses E δ c := by
  refine Quot.inductionOn c ?_
  intro s
  exact (sameClass (move γ s) (move δ s)).mpr ((orbit γ s.val _).mp ⟨δ, rfl⟩)

lemma onClassesRefl (c : Classes E x) :
    onClasses E (x := x) (y := x) (Iso.refl _) c = c := by
  refine Quot.inductionOn c ?_
  intro s
  exact congrArg classOf (show move (y := x) (Iso.refl _) s = s from
    Subtype.ext (reflTransport s.val))

lemma compose (γ : EtPath x y) (δ : EtPath y z) (c : Classes E x) :
    onClasses E δ (onClasses E γ c) = onClasses E (γ ≪≫ δ) c := by
  refine Quot.inductionOn c ?_
  intro s
  exact congrArg classOf (show move δ (move γ s) = move (γ ≪≫ δ) s from
    Subtype.ext (transTransport γ δ s.val).symm)

def identification (E : HomotopySequence M) (γ : EtPath x y) : Classes E x ≃ Classes E y where
  toFun := onClasses E γ
  invFun := onClasses E γ.symm
  left_inv c := (compose γ γ.symm c).trans
    ((independent _ (Iso.refl _) c).trans (onClassesRefl c))
  right_inv c := (compose γ.symm γ c).trans
    ((independent _ (Iso.refl _) c).trans (onClassesRefl c))

end
end EtaleTransport

open EtaleTransport

theorem OMA.solution : type_of% @OMA.S_mo_247808_c2.main := by
  intro M E
  refine ⟨pathsExist, fun _ _ γ V v => fixed γ V v, fun _ _ γ u => projection E γ u,
    fun a => ⟨induced a, inducedFrom a, uniqueInduced a⟩, ?_,
    fun _ u v => sameClass u v, ?_⟩
  · intro a s hs
    have ha := rationalSplits E a s hs
    exact ⟨ha, fun _ γ => ⟨transported E γ ha, orbit γ s⟩⟩
  let q (x y : Point M) := Classical.choice (pathsExist x y)
  refine ⟨fun x y => identification E (q x y), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x y γ u
    exact ⟨transported E γ u.property, independent (q x y) γ (classOf u)⟩
  · intro x
    apply Equiv.ext
    intro c
    exact (independent (q x x) (Iso.refl _) c).trans (onClassesRefl c)
  · intro x y z
    apply Equiv.ext
    intro c
    exact (compose (q x y) (q y z) c).trans (independent _ (q x z) c)
  · intro e he
    funext x y
    apply Equiv.ext
    intro c
    refine Quot.inductionOn c ?_
    intro u
    obtain ⟨_, hu⟩ := he.1 x y (q x y) u
    exact hu
