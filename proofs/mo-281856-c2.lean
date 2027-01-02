import OMAStatements.S_mo_281856_c2

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace

namespace OMA.S_mo_281856_c2

variable {S : Scheme.{0}} {G : Type} [Group G] {F : S.Etaleᵒᵖ ⥤ Type}

/- 在拟紧不可约的 étale 邻域上选取局部截面。 -/
structure Chart (F : S.Etaleᵒᵖ ⥤ Type) where
  U : S.Etale
  qc : CompactSpace U.left
  irr : IrreducibleSpace U.left
  s : Sections F U

lemma componentOpen {X : Type} [TopologicalSpace X] [NoetherianSpace X]
    (h : ∀ x : X, ∃! Z : Set X, Z ∈ irreducibleComponents X ∧ x ∈ Z)
    {Z : Set X} (hZ : Z ∈ irreducibleComponents X) : IsOpen Z := by
  have e : Z = (⋃₀ (irreducibleComponents X \ {Z}))ᶜ := by
    ext x
    constructor
    · rintro hx ⟨W, ⟨hW, hne⟩, hxW⟩
      exact hne ((h x).unique ⟨hW, hxW⟩ ⟨hZ, hx⟩)
    · intro hx
      obtain ⟨W, ⟨hW, hxW⟩, _⟩ := h x
      by_cases he : W = Z
      · exact he ▸ hxW
      · exact False.elim (hx ⟨W, ⟨hW, he⟩, hxW⟩)
  rw [e, Set.sUnion_eq_biUnion, isOpen_compl_iff]
  exact NoetherianSpace.finite_irreducibleComponents.sdiff.isClosed_biUnion
    fun W hW => isClosed_of_mem_irreducibleComponents W hW.1

lemma chartsCover [IsLocallyNoetherian S] (h : GeometricallyUnibranch S)
    (D : EtaleTorsor G F) (x : S) :
    ∃ i : Chart F, x ∈ Set.range i.U.hom := by
  obtain ⟨U, u, hu, ⟨s⟩⟩ := D.locally_inhabited x
  have : IsLocallyNoetherian U.left :=
    LocallyOfFiniteType.isLocallyNoetherian (X := U.left) (Y := S) U.hom
  obtain ⟨_, ⟨A : U.left.Opens, hA, rfl⟩, huA, _⟩ :=
    U.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ u) isOpen_univ
  let V : S.Etale := Scheme.Etale.mk (A.ι ≫ U.hom)
  let a : V ⟶ U := MorphismProperty.Over.homMk A.ι rfl
  let v : V.left := ⟨u, huA⟩
  have := IsLocallyNoetherian.component_noetherian (X := U.left) ⟨A, hA⟩
  have : NoetherianSpace V.left := noetherianSpace_of_isAffineOpen A hA
  obtain ⟨Z, ⟨hZ, hv⟩, _⟩ := h V v
  let B : V.left.Opens := ⟨Z, componentOpen (h V) hZ⟩
  let W : S.Etale := Scheme.Etale.mk (B.ι ≫ V.hom)
  let b : W ⟶ V := MorphismProperty.Over.homMk B.ι rfl
  have hc : CompactSpace W.left := isCompact_iff_compactSpace.mp (NoetherianSpace.isCompact Z)
  have hi : IrreducibleSpace W.left := Subtype.irreducibleSpace hZ.1
  exact ⟨⟨W, hc, hi, F.map (b ≫ a).op s⟩, ⟨v, hv⟩, hu⟩

/- 概形纤维积的点集一般不同于点集的纤维积。这里只用到每对相容点都可提升。 -/
lemma refinePoints {X Y Z : S.Etale} (b : X ⟶ Z) (c : Y ⟶ Z)
    (x : X.left) (y : Y.left) (e : b.left x = c.left y) :
    ∃ (W : S.Etale) (p : W ⟶ X) (q : W ⟶ Y) (w : W.left),
      p ≫ b = q ≫ c ∧ p.left w = x ∧ q.left w = y := by
  let l := pullback.fst b.left c.left
  let r := pullback.snd b.left c.left
  have he : l ≫ b.left = r ≫ c.left := pullback.condition
  let W : S.Etale := Scheme.Etale.mk (l ≫ X.hom)
  let p : W ⟶ X := MorphismProperty.Over.homMk l rfl
  let q : W ⟶ Y := MorphismProperty.Over.homMk r (by
    change r ≫ Y.hom = l ≫ X.hom
    rw [← MorphismProperty.Over.w b, ← MorphismProperty.Over.w c,
      ← Category.assoc, ← Category.assoc, he])
  obtain ⟨w, hw, hw'⟩ := Scheme.Pullback.exists_preimage_pullback x y e
  exact ⟨W, p, q, w, MorphismProperty.Over.Hom.ext he, hw, hw'⟩

variable (D : EtaleTorsor G F)

def transition {W : S.Etale} {i j : Chart F} (a : W ⟶ i.U) (b : W ⟶ j.U) :
    LocallyConstant W.left G :=
  D.d (F.map a.op i.s) (F.map b.op j.s)

lemma transition_map {W V : S.Etale} {i j : Chart F} (a : W ⟶ i.U) (b : W ⟶ j.U)
    (p : V ⟶ W) (v : V.left) :
    transition D (i := i) (j := j) (p ≫ a) (p ≫ b) v =
      transition D (i := i) (j := j) a b (p.left v) := by
  unfold transition
  rw [op_comp, op_comp, F.map_comp, F.map_comp]
  exact D.naturality p _ _ v

def occurs (i j : Chart F) (g : G) : Prop :=
  ∃ (W : S.Etale) (a : W ⟶ i.U) (b : W ⟶ j.U) (w : W.left),
    transition D (i := i) (j := j) a b w = g

/- 同一邻域到自身的全部过渡值均出现在一个拟紧的双重纤维积上。 -/
lemma finiteReturn [IsLocallyNoetherian S] (i : Chart F) :
    {g | occurs D i i g}.Finite := by
  let f₀ : i.U.left ⟶ S := i.U.hom
  have : CompactSpace i.U.left := i.qc
  have : QuasiCompact f₀ := inferInstance
  let l := pullback.fst i.U.hom i.U.hom
  let r := pullback.snd i.U.hom i.U.hom
  let W : S.Etale := Scheme.Etale.mk (l ≫ i.U.hom)
  let p : W ⟶ i.U := MorphismProperty.Over.homMk l rfl
  let q : W ⟶ i.U := MorphismProperty.Over.homMk r pullback.condition.symm
  have : CompactSpace W.left := inferInstanceAs (CompactSpace ↑(pullback f₀ f₀))
  apply (transition D (i := i) (j := i) p q).range_finite.subset
  rintro g ⟨T, a, b, t, rfl⟩
  let k := pullback.lift a.left b.left
    ((MorphismProperty.Over.w a).trans (MorphismProperty.Over.w b).symm)
  have hl : k ≫ l = a.left := pullback.lift_fst _ _ _
  have hr : k ≫ r = b.left := pullback.lift_snd _ _ _
  let f : T ⟶ W := MorphismProperty.Over.homMk k (by
    change k ≫ l ≫ i.U.hom = T.hom
    rw [← Category.assoc, hl]
    exact MorphismProperty.Over.w a)
  have ha : f ≫ p = a := MorphismProperty.Over.Hom.ext hl
  have hb : f ≫ q = b := MorphismProperty.Over.Hom.ext hr
  refine ⟨f.left t, ?_⟩
  rw [← transition_map D (i := i) (j := i) p q f t, ha, hb]

/- 把两个过渡值的非空开纤维投影到中间邻域。由 étale 映射的开放性和中间邻域的
不可约性，两像相交，故可在共同加细上应用余循环恒等式。 -/
lemma occurs_mul {i j k : Chart F} {g h : G}
    (hg : occurs D i j g) (hh : occurs D j k h) : occurs D i k (g * h) := by
  obtain ⟨X, a, b, x, hx⟩ := hg
  obtain ⟨Y, c, d, y, hy⟩ := hh
  let f := transition D (i := i) (j := j) a b
  let f' := transition D (i := j) (j := k) c d
  have : IrreducibleSpace j.U.left := j.irr
  have H := nonempty_preirreducible_inter
    (b.left.isOpenMap _ (f.isLocallyConstant.isOpen_fiber g))
    (c.left.isOpenMap _ (f'.isLocallyConstant.isOpen_fiber h))
    ⟨_, x, hx, rfl⟩ ⟨_, y, hy, rfl⟩
  obtain ⟨z, ⟨u, hu, eu⟩, ⟨v, hv, ev⟩⟩ := H
  obtain ⟨W, p, q, w, he, hp, hq⟩ := refinePoints b c u v (eu.trans ev.symm)
  have h₁ := transition_map D (i := i) (j := j) a b p w
  have h₂ := transition_map D (i := j) (j := k) c d q w
  rw [hp, he] at h₁
  rw [hq] at h₂
  refine ⟨W, p ≫ a, q ≫ d, w, ?_⟩
  rw [← h₁.trans (show f u = g from hu), ← h₂.trans (show f' v = h from hv)]
  exact (D.cocycle _ _ _ w).symm

lemma returns_one [IsLocallyNoetherian S] (ht : ∀ g : G, IsOfFinOrder g → g = 1)
    {i : Chart F} {g : G} (hg : occurs D i i g) : g = 1 := by
  apply ht
  apply finite_powers.mp
  apply (finiteReturn D i).subset
  intro a ha
  obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp ha
  change occurs D i i (g ^ n)
  clear ha
  induction n with
  | zero =>
    rw [pow_zero]
    obtain ⟨W, a, b, w, _⟩ := hg
    refine ⟨W, a, a, w, ?_⟩
    exact mul_left_cancel ((D.cocycle (F.map a.op i.s) (F.map a.op i.s)
      (F.map a.op i.s) w).trans (mul_one _).symm)
  | succ n ih =>
    rw [pow_succ]
    exact occurs_mul D ih hg

/- 在每个相交等价类内选一个参照邻域，用到它的过渡值平移局部截面。 -/
lemma chooseTranslations [IsLocallyNoetherian S] (ht : ∀ g : G, IsOfFinOrder g → g = 1) :
    ∃ t : Chart F → G, ∀ i j g, occurs D i j g → t i = g * t j := by
  let R (i j : Chart F) := ∃ g, occurs D i j g
  have sym : ∀ {i j}, R i j → R j i := by
    rintro i j ⟨g, W, a, b, w, _⟩
    exact ⟨_, W, b, a, w, rfl⟩
  let E : Setoid (Chart F) := {
    r := R
    iseqv := {
      refl := fun i => ⟨_, i.U, 𝟙 _, 𝟙 _, i.irr.toNonempty.some, rfl⟩
      symm := sym
      trans := by
        rintro i j k ⟨g, hg⟩ ⟨h, hh⟩
        exact ⟨_, occurs_mul D hg hh⟩
    }
  }
  let ref (i : Chart F) := (Quotient.mk E i).out
  have hh (i : Chart F) : R i (ref i) := sym (Quotient.mk_out (s := E) i)
  unfold R at hh
  choose t ht' using hh
  refine ⟨t, fun i j g hg => ?_⟩
  have e : ref i = ref j := congrArg Quotient.out
    (show Quotient.mk E i = Quotient.mk E j from Quotient.sound ⟨g, hg⟩)
  have hi := ht' i
  rw [e] at hi
  obtain ⟨a, ha⟩ := sym (show R i (ref j) from ⟨_, hi⟩)
  refine mul_right_cancel (show t i * a = (g * t j) * a from ?_)
  exact (returns_one D ht (occurs_mul D hi ha)).trans
    (returns_one D ht (occurs_mul D (occurs_mul D hg (ht' j)) ha)).symm

include D in
lemma globalSection [IsLocallyNoetherian S] (h : GeometricallyUnibranch S)
    (ht : ∀ g : G, IsOfFinOrder g → g = 1) :
    Nonempty (Sections F (Scheme.Etale.mk (𝟙 S))) := by
  obtain ⟨t, et⟩ := chooseTranslations D ht
  have ex (i : Chart F) := (D.bijective i.s).surjective (LocallyConstant.const _ (t i))
  choose s hs using ex
  let π (i : Chart F) : i.U ⟶ Scheme.Etale.mk (𝟙 S) :=
    MorphismProperty.Over.homMk i.U.hom (Category.comp_id _)
  have cover : Sieve.ofArrows _ π ∈ S.smallEtaleTopology _ := by
    apply (Scheme.ofArrows_mem_smallEtaleTopology_iff π).mpr
    apply Set.eq_univ_of_forall
    intro x
    exact Set.mem_iUnion.mpr (chartsCover h D x)
  have glue := (Presieve.isSheafFor_arrows_iff F π).mp
    ((Presieve.isSheafFor_iff_generate _).mpr (D.sheaf _ cover))
  have compat : Presieve.Arrows.Compatible F π s := by
    intro i j W a b _
    apply (D.bijective (F.map a.op i.s)).injective
    apply LocallyConstant.ext
    intro w
    rw [← D.cocycle (F.map a.op i.s) (F.map b.op j.s) (F.map b.op (s j)) w,
      D.naturality, D.naturality b, hs, hs]
    exact et i j _ ⟨W, a, b, w, rfl⟩
  exact ⟨(glue s compat).choose⟩

end OMA.S_mo_281856_c2

theorem OMA.solution : type_of% @OMA.S_mo_281856_c2.main := by
  intro S _ h G _ ht F D
  exact OMA.S_mo_281856_c2.globalSection D h ht
