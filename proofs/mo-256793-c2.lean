import OMAStatements.S_mo_256793_c2

open CategoryTheory CategoryTheory.Limits CategoryTheory.Endofunctor
open Cardinal Order
namespace AlgebraColimits


/- 两个对象的离散范畴中，滤过图的所有箭头都可逆。-/
lemma discreteExample :
    HasFilteredColimits (Discrete Bool) ∧
      (∃ P : ObjectProperty (Discrete Bool), ObjectProperty.Small.{0} P ∧
        P.IsStrongGenerator ∧ P ≤ ObjectProperty.isFinitelyPresentable.{0} (Discrete Bool)) ∧
      ¬ HasInitial (Discrete Bool) := by
  refine ⟨⟨fun J _ h ↦ ⟨fun F ↦ ?_⟩⟩, ⟨⊤, inferInstance, ?_, ?_⟩, ?_⟩
  · exact Functor.IsEventuallyConstantFrom.hasColimit (i₀ := h.nonempty.some)
      (fun _ _ ↦ by infer_instance)
  · rw [ObjectProperty.isStrongGenerator_iff]
    exact ⟨fun _ _ _ _ _ ↦ Subsingleton.elim _ _, fun _ _ _ _ _ ↦ by infer_instance⟩
  · intro X _
    apply isFinitelyPresentable_iff_preservesFilteredColimits.mpr
    refine ⟨fun J _ h ↦ ⟨fun {F} ↦ ⟨fun {c} _ ↦ ⟨?_⟩⟩⟩⟩
    let G := coyoneda.obj (Opposite.op X)
    have : IsIso ((G.mapCocone c).ι.app h.nonempty.some) := by
      change IsIso (G.map (c.ι.app _))
      infer_instance
    exact Functor.IsEventuallyConstantFrom.isColimitOfIsIso (F := F ⋙ G)
      (i₀ := h.nonempty.some) (fun _ f ↦ by
        change IsIso (G.map (F.map f))
        infer_instance) (G.mapCocone c)
  · intro h
    have a := Discrete.eq_of_hom (initial.to (Discrete.mk true))
    have b := Discrete.eq_of_hom (initial.to (Discrete.mk false))
    exact (by decide : true ≠ false) (a.symm.trans b)

section Bounds
open CardinalDirectedPoset

/- 选取 μ = (2^m)⁺，使每个大小小于 μ 的集合的所有 κ-小子集仍少于 μ 个。 -/
lemma rankBound (κ b : Cardinal.{0}) [Fact κ.IsRegular] :
    ∃ (μ : Cardinal.{0}) (_ : Fact μ.IsRegular), b ≤ μ ∧ κ < μ ∧
      ∀ (X : Type) (_ : HasCardinalLT X μ),
        ∃ Y : Set (SetCardinalLT κ X), HasCardinalLT Y μ ∧ IsCofinal Y := by
  let m := max b κ
  have hk : κ ≤ m := le_max_right _ _
  have hm : ℵ₀ ≤ m := (IsRegular.aleph0_le Fact.out).trans hk
  have he := (Cardinal.cantor m).le
  refine ⟨succ (2 ^ m), ⟨isRegular_succ (hm.trans he)⟩,
    (le_max_left b κ).trans (he.trans (le_succ _)), lt_succ_iff.mpr (hk.trans he), ?_⟩
  intro X hX
  refine ⟨Set.univ, ?_, fun S ↦ ⟨S, Set.mem_univ _, le_rfl⟩⟩
  rw [hasCardinalLT_iff_cardinal_mk_lt, lt_succ_iff] at hX ⊢
  let e : SetCardinalLT κ X → { S : Set X // #S ≤ m } :=
    fun S ↦ ⟨S.val, le_trans (le_of_lt (by simpa only [hasCardinalLT_iff_cardinal_mk_lt] using S.prop)) hk⟩
  have inj : Function.Injective e := fun _ _ h ↦ Subtype.ext (congrArg (fun s : { S : Set X // #S ≤ m } ↦ s.val) h)
  apply (mk_set_le _).trans
  apply (mk_le_of_injective inj).trans
  apply (mk_bounded_set_le X m).trans
  apply (power_le_power_right (max_le hX (hm.trans he))).trans
  rw [← Cardinal.power_mul, Cardinal.mul_eq_self hm]

variable {κ μ : Cardinal.{0}} [Fact κ.IsRegular] [Fact μ.IsRegular]
  {I : Type} [PartialOrder I] [IsCardinalFiltered I κ]

abbrev Pieces (I : Type) [PartialOrder I] (κ μ : Cardinal.{0}) [Fact κ.IsRegular] :=
  {S : Set I // IsCardinalFiltered S κ ∧ HasCardinalLT S μ}

lemma piecesCover (h : κ < μ)
    (hμ : ∀ (X : Type) (_ : HasCardinalLT X μ),
      ∃ Y : Set (SetCardinalLT κ X), HasCardinalLT Y μ ∧ IsCofinal Y) :
    ∀ A : Set I, HasCardinalLT A μ → ∃ S : Pieces I κ μ, A ⊆ S.val := by
  intro A hA
  obtain ⟨B, hB, h₁, h₂⟩ :=
    Cardinal.SharplyLT.exists_isCardinalFiltered_set_of_exists_cofinal h hμ A hA
  exact ⟨⟨B, h₁, h₂⟩, hB⟩

omit [IsCardinalFiltered I κ] in
lemma piecesFiltered (cover : ∀ A : Set I, HasCardinalLT A μ →
    ∃ S : Pieces I κ μ, A ⊆ S.val) : IsCardinalFiltered (Pieces I κ μ) μ := by
  apply isCardinalFiltered_preorder
  intro K f hK
  obtain ⟨S, hS⟩ := cover (⋃ k, (f k).val)
    (hasCardinalLT_iUnion _ (by rwa [hasCardinalLT_iff_cardinal_mk_lt]) (fun k ↦ (f k).prop.2))
  exact ⟨S, fun k ↦ (Set.subset_iUnion (fun k ↦ (f k).val) k).trans hS⟩

lemma arrowBound {S : Type} [PartialOrder S] (hS : HasCardinalLT S μ) :
    HasCardinalLT (Arrow S) μ := by
  apply (hasCardinalLT_prod (IsRegular.aleph0_le Fact.out) hS hS).of_injective
    (fun f ↦ (f.left, f.right))
  rintro ⟨x,y,f⟩ ⟨a,b,g⟩ h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  congr 1
  exact Subsingleton.elim _ _

end Bounds


section Reindex
variable {D : Type 1} [Category.{0} D] {κ μ : Cardinal.{0}}
  [Fact κ.IsRegular] [Fact μ.IsRegular] [HasCardinalFilteredColimits D κ]
  {I : Type} [PartialOrder I]

/- 把原图按有界的 κ-定向子集分块。先在各块取余极限，再用覆盖性粘合余锥。 -/
set_option maxHeartbeats 1000000 in
lemma regroup {P : ObjectProperty D}
    (cover : ∀ A : Set I, HasCardinalLT A μ → ∃ S : Pieces I κ μ, A ⊆ S.val)
    {F : I ⥤ D} {c : Cocone F} (hc : IsColimit c) (hp : ∀ i, P (F.obj i)) :
    (P.colimitsCardinalClosure μ).colimitsOfShape (Pieces I κ μ) c.pt := by
  let B := Pieces I κ μ
  have hfil := piecesFiltered cover
  have := isFiltered_of_isCardinalFiltered (Pieces I κ μ) μ
  let r (S : B) : S.val ⥤ I := Monotone.functor (f := Subtype.val) (fun _ _ h ↦ h)
  let d (S : B) := r S ⋙ F
  have inst (S : B) : HasColimit (d S) := by
    have := S.prop.1
    have := HasCardinalFilteredColimits.hasColimitsOfShape D κ S.val
    infer_instance
  let a (S : B) (i : I) (hi : i ∈ S.val) : F.obj i ⟶ colimit (d S) :=
    colimit.ι (d S) ⟨i,hi⟩
  have aw (S : B) {i j : I} (hi : i ∈ S.val) (hj : j ∈ S.val) (f : i ⟶ j) :
      F.map f ≫ a S j hj = a S i hi :=
    colimit.w (d S) (homOfLE (show (⟨i,hi⟩ : S.val) ≤ ⟨j,hj⟩ from leOfHom f))
  let m {S T : B} (f : S ⟶ T) : colimit (d S) ⟶ colimit (d T) :=
    colimit.desc (d S) {
      pt := colimit (d T)
      ι.app i := a T i.val ((show S.val ⊆ T.val from leOfHom f) i.prop)
      ι.naturality := fun i j g ↦ by
        erw [Functor.const_obj_map, Category.comp_id]
        exact aw T _ _ ((r S).map g) }
  have am {S T : B} (f : S ⟶ T) (i : I) (hi : i ∈ S.val) :
      a S i hi ≫ m f = a T i ((show S.val ⊆ T.val from leOfHom f) hi) := by unfold a; apply colimit.ι_desc
  let G : B ⥤ D := {
    obj S := colimit (d S)
    map := m
    map_id S := by
      apply colimit.hom_ext
      intro i
      rw [Category.comp_id]
      exact am (𝟙 S) i.val i.prop
    map_comp := fun {S T U} f g ↦ by
      apply colimit.hom_ext
      intro i
      change a S i.val i.prop ≫ m (f ≫ g) = a S i.val i.prop ≫ m f ≫ m g
      rw [am (f ≫ g), ← Category.assoc, am f, am g] }
  let p (S : B) : G.obj S ⟶ c.pt := colimit.desc (d S) (c.whisker (r S))
  have ap (S : B) (i : I) (hi : i ∈ S.val) : a S i hi ≫ p S = c.ι.app i :=
    by unfold a; apply colimit.ι_desc
  let t : Cocone G := {
    pt := c.pt
    ι.app := p
    ι.naturality := fun S T f ↦ by
      erw [Functor.const_obj_map, Category.comp_id]
      apply colimit.hom_ext
      intro i
      change a S i.val i.prop ≫ m f ≫ p T = a S i.val i.prop ≫ p S
      rw [← Category.assoc, am f, ap, ap] }
  choose s hs using fun i : I ↦ cover {i} (hasCardinalLT_of_finite _ _ (IsRegular.aleph0_le Fact.out))
  have mem (i : I) : i ∈ (s i).val := hs i (Set.mem_singleton i)
  let leg (u : Cocone G) (i : I) := a (s i) i (mem i) ≫ u.ι.app (s i)
  have compat (u : Cocone G) (S : B) (i : I) (hi : i ∈ S.val) :
      a S i hi ≫ u.ι.app S = leg u i := by
    let f := IsFiltered.leftToMax S (s i)
    let g := IsFiltered.rightToMax S (s i)
    unfold leg
    rw [← u.w f, ← u.w g, ← Category.assoc, ← Category.assoc]
    exact congrArg (fun z ↦ z ≫ u.ι.app _) ((am f i hi).trans (am g i (mem i)).symm)
  let glue (u : Cocone G) : Cocone F := {
    pt := u.pt
    ι.app := leg u
    ι.naturality := fun i j f ↦ by
      obtain ⟨S, hS⟩ := cover {i,j} (hasCardinalLT_of_finite _ _ (IsRegular.aleph0_le Fact.out))
      have hi : i ∈ S.val := hS (by simp)
      have hj : j ∈ S.val := hS (by simp)
      erw [Functor.const_obj_map, Category.comp_id, ← compat u S i hi, ← compat u S j hj,
        ← Category.assoc, aw] }
  have ht : IsColimit t := {
    desc u := hc.desc (glue u)
    fac u S := by
      apply colimit.hom_ext
      intro i
      change a S i.val i.prop ≫ p S ≫ hc.desc (glue u) = a S i.val i.prop ≫ u.ι.app S
      rw [← Category.assoc, ap, hc.fac, compat]
    uniq u z hz := by
      apply hc.hom_ext
      intro i
      rw [hc.fac, ← ap (s i) i (mem i), Category.assoc]
      exact congrArg (fun v ↦ a (s i) i (mem i) ≫ v) (hz (s i)) }
  refine ⟨{ diag := G, ι := t.ι, isColimit := ht, prop_diag_obj := ?_ }⟩
  intro S
  have := P.isClosedUnderColimitsOfShape_colimitsCardinalClosure μ S.val (arrowBound S.prop.2)
  exact (P.colimitsCardinalClosure μ).prop_colimit (d S)
    (fun i ↦ P.le_colimitsCardinalClosure μ _ (hp i.val))

end Reindex

lemma largeGenerator (D : Type 1) [Category.{0} D] [IsAccessibleCategory.{0} D]
    (b : Cardinal.{0}) :
    ∃ (μ : Cardinal.{0}) (_ : Fact μ.IsRegular), b ≤ μ ∧ HasCardinalFilteredGenerator D μ := by
  obtain ⟨κ, _, _⟩ := IsAccessibleCategory.exists_cardinal.{0} D
  obtain ⟨μ, _, hb, hκ, hμ⟩ := rankBound κ b
  obtain ⟨P, _, hp⟩ := HasCardinalFilteredGenerator.exists_generator D κ
  refine ⟨μ, inferInstance, hb, ObjectProperty.IsCardinalFilteredGenerator.hasCardinalFilteredGenerator
    (P := P.colimitsCardinalClosure μ) ⟨P.colimitsCardinalClosure_le_isCardinalPresentable
      (hp.le_isCardinalPresentable.trans (isCardinalPresentable_monotone D hκ.le)), ?_⟩⟩
  intro X
  obtain ⟨J, _, _, ⟨p⟩⟩ := hp.exists_colimitsOfShape X
  obtain ⟨I, _, _, F, _⟩ := IsCardinalFiltered.exists_cardinal_directed J κ
  have cover := piecesCover (I := I) hκ hμ
  exact ⟨Pieces I κ μ, inferInstance, piecesFiltered cover,
    regroup cover ((Functor.Final.isColimitWhiskerEquiv F _).symm p.isColimit)
      (fun i ↦ p.prop_diag_obj (F.obj i))⟩


section SolutionSets

variable {D E : Type 1} [Category.{0} D] [Category.{0} E]

lemma solutions (G : D ⥤ E)
    (h : ∀ A : E, ∃ (P : ObjectProperty D) (_ : ObjectProperty.Small.{0} P),
      ∀ (X : D) (f : A ⟶ G.obj X), ∃ (Y : D) (_ : P Y) (g : A ⟶ G.obj Y)
        (t : Y ⟶ X), g ≫ G.map t = f) : SolutionSetCondition.{0} G := by
  intro A
  obtain ⟨P, _, hp⟩ := h A
  let V := Σ Y : Subtype P, A ⟶ G.obj Y.val
  let e := equivShrink.{0} V
  refine ⟨Shrink.{0} V, fun i ↦ (e.symm i).1.val, fun i ↦ (e.symm i).2, ?_⟩
  intro X f
  obtain ⟨Y, hY, g, t, ht⟩ := hp X f
  let z : V := ⟨⟨Y,hY⟩,g⟩
  have lift (v : V) (hv : v = z) : ∃ t : v.1.val ⟶ X, v.2 ≫ G.map t = f := by
    subst v
    exact ⟨t, ht⟩
  exact ⟨e z, lift _ (e.symm_apply_apply z)⟩

lemma accessibleSolutions [IsAccessibleCategory.{0} D] [IsAccessibleCategory.{0} E]
    (G : D ⥤ E) (κ : Cardinal.{0}) [Fact κ.IsRegular] [G.IsCardinalAccessible κ] :
    SolutionSetCondition.{0} G := by
  apply solutions
  intro A
  obtain ⟨ν, _, hν⟩ := (inferInstance : IsPresentable.{0} A).exists_cardinal
  obtain ⟨μ, _, hm, _⟩ := largeGenerator D (max κ ν)
  have := G.isCardinalAccessible_of_le ((le_max_left κ ν).trans hm)
  have := isCardinalPresentable_of_le A ((le_max_right κ ν).trans hm)
  obtain ⟨P, _, hp⟩ := HasCardinalFilteredGenerator.exists_small_generator D μ
  refine ⟨P, inferInstance, ?_⟩
  intro X f
  obtain ⟨J, _, _, ⟨p⟩⟩ := hp.exists_colimitsOfShape X
  have := G.preservesColimitsOfShape_of_isCardinalAccessible μ J
  obtain ⟨j, g, hg⟩ := IsCardinalPresentable.exists_hom_of_isColimit μ
    (isColimitOfPreserves G p.isColimit) f
  exact ⟨p.diag.obj j, p.prop_diag_obj j, g, p.ι.app j, hg⟩


/- 先把所有分量提升到同一阶段，再同时令所有自然性等式成立。 -/
lemma factorCocone {J : Type} [SmallCategory J] (A : J ⥤ D)
    (μ : Cardinal.{0}) [Fact μ.IsRegular] (hj : HasCardinalLT J μ)
    (ha : HasCardinalLT (Arrow J) μ) [∀ j, IsCardinalPresentable (A.obj j) μ]
    {K : Type} [SmallCategory K] [IsCardinalFiltered K μ]
    {F : K ⥤ D} {c : Cocone F} (hc : IsColimit c)
    (f : A ⟶ (Functor.const J).obj c.pt) :
    ∃ (k : K) (g : A ⟶ (Functor.const J).obj (F.obj k)),
      g ≫ (Functor.const J).map (c.ι.app k) = f := by
  choose i t ht using fun j ↦ IsCardinalPresentable.exists_hom_of_isColimit μ hc (f.app j)
  let k := IsCardinalFiltered.max i hj
  let a (j : J) : A.obj j ⟶ F.obj k := t j ≫ F.map (IsCardinalFiltered.toMax i hj j)
  have af (j : J) : a j ≫ c.ι.app k = f.app j := by
    dsimp only [a]
    rw [Category.assoc, c.w, ht]
  have rel (x : Arrow J) :
      (A.map x.hom ≫ a x.right) ≫ c.ι.app k = a x.left ≫ c.ι.app k := by
    rw [Category.assoc, af, af, f.naturality]
    simp
  choose l u hu using fun x : Arrow J ↦
    IsCardinalPresentable.exists_eq_of_isColimit' μ hc _ _ (rel x)
  obtain ⟨m, v, w, hv⟩ := IsCardinalFiltered.wideSpan u ha
  let g : A ⟶ (Functor.const J).obj (F.obj m) := {
    app j := a j ≫ F.map w
    naturality := fun j j' z ↦ by
      erw [Functor.const_obj_map, Category.comp_id, ← Category.assoc, ← hv (Arrow.mk z),
        F.map_comp]
      rw [← Category.assoc (A.map z ≫ a j'), ← Category.assoc (a j)]
      exact congrArg (fun q ↦ q ≫ F.map (v (Arrow.mk z))) (hu (Arrow.mk z)) }
  refine ⟨m, g, ?_⟩
  ext j
  change (a j ≫ F.map w) ≫ c.ι.app m = f.app j
  rw [Category.assoc, c.w, af]

lemma diagonalSolutions (D : Type 1) [Category.{0} D] [IsAccessibleCategory.{0} D]
    (J : Type) [SmallCategory J] :
    SolutionSetCondition.{0} (Functor.const J : D ⥤ (J ⥤ D)) := by
  apply solutions
  intro A
  choose ν hν hA using fun j ↦ (inferInstance : IsPresentable.{0} (A.obj j)).exists_cardinal
  obtain ⟨μ, _, hm, _⟩ := largeGenerator D (max (succ #J) (max (succ #(Arrow J)) (⨆ j, ν j)))
  have hj : HasCardinalLT J μ := by
    rw [hasCardinalLT_iff_cardinal_mk_lt]
    exact (lt_succ _).trans_le ((le_max_left _ _).trans hm)
  have ha : HasCardinalLT (Arrow J) μ := by
    rw [hasCardinalLT_iff_cardinal_mk_lt]
    exact (lt_succ _).trans_le ((le_max_left _ _).trans ((le_max_right _ _).trans hm))
  have pres (j : J) : IsCardinalPresentable (A.obj j) μ := by
    have := hν j
    have := hA j
    exact isCardinalPresentable_of_le (A.obj j) ((le_ciSup Cardinal.bddAbove_of_small j).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hm)))
  obtain ⟨P, _, hp⟩ := HasCardinalFilteredGenerator.exists_small_generator D μ
  refine ⟨P, inferInstance, ?_⟩
  intro X f
  obtain ⟨K, _, _, ⟨p⟩⟩ := hp.exists_colimitsOfShape X
  obtain ⟨k, g, hg⟩ := factorCocone A μ hj ha p.isColimit f
  exact ⟨p.diag.obj k, p.prop_diag_obj k, g, p.ι.app k, hg⟩

end SolutionSets


section Lifting

variable {C : Type 1} [Category.{0} C] {T : C ⥤ C} {J : Type} [SmallCategory J]

/- 遗忘函子创生极限，无需 T 保持极限。 -/
lemma liftLimit (F : J ⥤ Algebra T) [HasLimit (F ⋙ Algebra.forget T)] :
    HasLimit F ∧ PreservesLimit F (Algebra.forget T) := by
  let U := Algebra.forget T
  let D := F ⋙ U
  let p (j : J) : limit D ⟶ (F.obj j).a := limit.π D j
  have pw {i j : J} (f : i ⟶ j) : p i ≫ (F.map f).f = p j := limit.w D f
  let s : Cone D := {
    pt := T.obj (limit D)
    π.app j := T.map (p j) ≫ (F.obj j).str
    π.naturality := fun i j f ↦ by
      change 𝟙 _ ≫ T.map (p j) ≫ (F.obj j).str =
        (T.map (p i) ≫ (F.obj i).str) ≫ (F.map f).f
      rw [Category.id_comp, Category.assoc, ← (F.map f).h, ← T.map_comp_assoc, pw] }
  let A : Algebra T := ⟨limit D, limit.lift D s⟩
  have ap (j : J) : A.str ≫ p j = T.map (p j) ≫ (F.obj j).str := limit.lift_π s j
  let c : Cone F := {
    pt := A
    π.app j := ⟨p j, (ap j).symm⟩
    π.naturality := fun i j f ↦ by
      erw [Functor.const_obj_map, Category.id_comp]
      exact Algebra.ext (pw f).symm }
  let m (t : Cone F) : t.pt.a ⟶ limit D := limit.lift D (U.mapCone t)
  have mp (t : Cone F) (j : J) : m t ≫ p j = (t.π.app j).f := limit.lift_π (U.mapCone t) j
  have hc : IsLimit c := {
    lift t := ⟨m t, by
      apply limit.hom_ext
      intro j
      change (T.map (m t) ≫ A.str) ≫ p j = (t.pt.str ≫ m t) ≫ p j
      rw [Category.assoc, ap, ← T.map_comp_assoc, mp, (t.π.app j).h, Category.assoc, mp]
      rfl⟩
    fac t j := Algebra.ext (mp t j)
    uniq t g hg := by
      apply Algebra.ext
      apply limit.hom_ext
      intro j
      change g.f ≫ p j = m t ≫ p j
      rw [mp]
      exact congrArg Algebra.Hom.f (hg j) }
  exact ⟨⟨⟨c, hc⟩⟩, preservesLimit_of_preserves_limit_cone hc (limit.isLimit D)⟩

/- 若 T 保持底图的余极限，则用保持后的泛性质构造结构映射。 -/
lemma liftColimit (F : J ⥤ Algebra T) [HasColimit (F ⋙ Algebra.forget T)]
    [PreservesColimit (F ⋙ Algebra.forget T) T] :
    PreservesColimit F (Algebra.forget T) := by
  let U := Algebra.forget T
  let D := F ⋙ U
  let p (j : J) : (F.obj j).a ⟶ colimit D := colimit.ι D j
  have pw {i j : J} (f : i ⟶ j) : (F.map f).f ≫ p j = p i := colimit.w D f
  let s : Cocone (D ⋙ T) := {
    pt := colimit D
    ι.app j := (F.obj j).str ≫ p j
    ι.naturality := fun i j f ↦ by
      change T.map (F.map f).f ≫ (F.obj j).str ≫ p j = ((F.obj i).str ≫ p i) ≫ 𝟙 _
      rw [Category.comp_id, ← Category.assoc, (F.map f).h, Category.assoc, pw] }
  let h := isColimitOfPreserves T (colimit.isColimit D)
  let A : Algebra T := ⟨colimit D, h.desc s⟩
  have ap (j : J) : T.map (p j) ≫ A.str = (F.obj j).str ≫ p j := h.fac s j
  let c : Cocone F := {
    pt := A
    ι.app j := ⟨p j, ap j⟩
    ι.naturality := fun i j f ↦ by
      erw [Functor.const_obj_map, Category.comp_id]
      exact Algebra.ext (pw f) }
  let m (t : Cocone F) : colimit D ⟶ t.pt.a := colimit.desc D (U.mapCocone t)
  have pm (t : Cocone F) (j : J) : p j ≫ m t = (t.ι.app j).f :=
    colimit.ι_desc (U.mapCocone t) j
  have hc : IsColimit c := {
    desc t := ⟨m t, by
      apply h.hom_ext
      intro j
      change T.map (p j) ≫ T.map (m t) ≫ t.pt.str = T.map (p j) ≫ A.str ≫ m t
      rw [← T.map_comp_assoc, pm, ← Category.assoc, ap, Category.assoc, pm]
      exact (t.ι.app j).h⟩
    fac t j := Algebra.ext (pm t j)
    uniq t g hg := by
      apply Algebra.ext
      apply colimit.hom_ext
      intro j
      change p j ≫ g.f = p j ≫ m t
      rw [pm]
      exact congrArg Algebra.Hom.f (hg j) }
  exact preservesColimit_of_preserves_colimit_cocone hc (colimit.isColimit D)

end Lifting



/- 小生成族中的对象到给定图的锥构成一个本质小的范畴。
   它们的余极限是弱终锥，再对偶地应用弱始对象定理。 -/
lemma baseComplete (C : Type 1) [Category.{0} C] (κ : Cardinal.{0})
    [Fact κ.IsRegular] [IsCardinalLocallyPresentable C κ] : HasLimits C := by
  obtain ⟨P, _, hp⟩ := HasCardinalFilteredGenerator.exists_generator C κ
  constructor
  intro J _
  let G : C ⥤ (J ⥤ C) := Functor.const J
  apply hasLimitsOfShape_iff_isLeftAdjoint_const.mpr
  apply isLeftAdjoint_iff_hasTerminal_costructuredArrow.mpr
  intro X
  let L := CostructuredArrow.pre P.ι G X
  have : HasColimitsOfShape (CostructuredArrow (P.ι ⋙ G) X) (CostructuredArrow G X) :=
    hasColimitsOfShape_of_equivalence (equivSmallModel.{0} _).symm
  let W := colimit L
  have weak (Y : CostructuredArrow G X) : Nonempty (Y ⟶ W) := by
    obtain ⟨K, _, _, ⟨p⟩⟩ := hp.exists_colimitsOfShape Y.left
    let q (k : K) : CostructuredArrow (P.ι ⋙ G) X :=
      CostructuredArrow.mk (Y := ⟨p.diag.obj k, p.prop_diag_obj k⟩)
        (G.map (p.ι.app k) ≫ Y.hom)
    let t : Cocone p.diag := {
      pt := W.left
      ι.app k := (colimit.ι L (q k)).left
      ι.naturality := fun i j f ↦ by
        let g : q i ⟶ q j := CostructuredArrow.homMk (ObjectProperty.homMk (p.diag.map f)) (by
          change G.map (p.diag.map f) ≫ G.map (p.ι.app j) ≫ Y.hom = G.map (p.ι.app i) ≫ Y.hom
          rw [← G.map_comp_assoc, p.w])
        erw [Functor.const_obj_map, Category.comp_id]
        exact congrArg (fun z ↦ z.left) (colimit.w L g) }
    refine ⟨CostructuredArrow.homMk (p.isColimit.desc t) ?_⟩
    apply (isColimitOfPreserves G p.isColimit).hom_ext
    intro k
    change G.map (p.ι.app k) ≫ G.map (p.isColimit.desc t) ≫ W.hom =
      G.map (p.ι.app k) ≫ Y.hom
    erw [← G.map_comp_assoc, p.isColimit.fac t k]
    exact CostructuredArrow.w (colimit.ι L (q k))
  have : HasInitial (CostructuredArrow G X)ᵒᵖ :=
    hasInitial_of_weakly_initial_and_hasWideEqualizers (T := Opposite.op W)
      (fun Y ↦ ⟨(weak Y.unop).some.op⟩)
  exact hasTerminal_of_hasInitial_op

lemma freeStrong {C D : Type 1} [Category.{0} C] [Category.{0} D]
    {F : C ⥤ D} {U : D ⥤ C} (adj : F ⊣ U) [U.Faithful] [U.ReflectsIsomorphisms]
    {P : ObjectProperty C} (hp : P.IsStrongGenerator) : (P.strictMap F).IsStrongGenerator := by
  rw [ObjectProperty.isStrongGenerator_iff]
  constructor
  · intro X Y f g h
    apply U.map_injective
    apply hp.isSeparating
    intro A ha t
    apply (adj.homEquiv A Y).symm.injective
    rw [adj.homEquiv_naturality_right_symm, adj.homEquiv_naturality_right_symm]
    exact h _ (P.strictMap_obj F ha) _
  · intro X Y i hi h
    have : Mono (U.map i) := by
      constructor
      intro Z f g e
      apply (adj.homEquiv Z X).symm.injective
      apply (cancel_mono i).mp
      rw [← adj.homEquiv_naturality_right_symm, ← adj.homEquiv_naturality_right_symm, e]
    suffices IsIso (U.map i) from isIso_of_reflects_iso i U
    apply hp.isIso_of_mono
    intro A ha t
    obtain ⟨s, hs⟩ := h _ (P.strictMap_obj F ha) ((adj.homEquiv A Y).symm t)
    refine ⟨adj.homEquiv A X s, ?_⟩
    change adj.homEquiv A X s ≫ U.map i = t
    change s ≫ i = _ at hs
    rw [← adj.homEquiv_naturality_right, hs, Equiv.apply_symm_apply]

end AlgebraColimits

open AlgebraColimits

theorem OMA.solution : type_of% @OMA.S_mo_256793_c2.main := by
  refine ⟨discreteExample, ?_⟩
  intro C _ κ _ _ T _ _
  have := baseComplete C κ
  let U := Algebra.forget T
  have : IsAccessibleCategory.{0} C := ⟨κ, inferInstance, inferInstance⟩
  have : HasLimits (Algebra T) := ⟨fun _ _ ↦ ⟨fun F ↦ (liftLimit F).1⟩⟩
  have : PreservesLimits U := ⟨fun {_} _ ↦ ⟨fun {F} ↦ (liftLimit F).2⟩⟩
  have : U.IsCardinalAccessible κ := by
    constructor
    intro J _ _
    have := T.preservesColimitsOfShape_of_isCardinalAccessible κ J
    exact ⟨fun {F} ↦ liftColimit F⟩
  -- 先用一般伴随函子定理得到自由代数，此时尚无代数范畴的余完备性。
  have sol := accessibleSolutions U κ
  have : U.IsRightAdjoint :=
    isRightAdjoint_of_preservesLimits_of_solutionSetCondition U sol
  let F := U.leftAdjoint
  let adj : F ⊣ U := Adjunction.ofIsRightAdjoint U
  obtain ⟨P, _, hp, hκ⟩ := (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator C κ).1
    inferInstance
  have hs := freeStrong adj hp
  have hp' : P.strictMap F ≤ isCardinalPresentable (Algebra T) κ := by
    rintro _ ⟨X,hX⟩
    have : IsCardinalPresentable X κ := hκ X hX
    exact adj.isCardinalPresentable_leftAdjoint_obj κ X
  -- 对角函子的解集给出余极限。至此才可用强生成族判据确定原来的基数。
  have col : HasColimits (Algebra T) :=
    ⟨fun J _ ↦ hasColimitsOfShape_iff_isRightAdjoint_const.2
      (isRightAdjoint_of_preservesLimits_of_solutionSetCondition _
        (diagonalSolutions (Algebra T) J))⟩
  refine ⟨sol, diagonalSolutions (Algebra T), col,
    ⟨F, adj, P, inferInstance, hp, hκ, inferInstance, hs, hp'⟩, ?_⟩
  exact (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator (Algebra T) κ).2
    ⟨P.strictMap F, inferInstance, hs, hp'⟩

