import OMAStatements.S_mo_352639_c2

open OMA.S_mo_352639_c2 Set Function Filter
open scoped Topology

namespace FlagSpinProof

variable {X E B K : Type} [TopologicalSpace X] [TopologicalSpace E]
  [TopologicalSpace B] [TopologicalSpace K] [Group K]

/- 固定 x 时两个候选值的图都是紧的。取只包住第一张图的紧邻域。
在 x 附近，任何提升的图均避开此邻域的边界，故由连通性留在内部。 -/
theorem joint [T2Space X] [LocallyCompactSpace X] [T2Space E]
    [T2Space K] [ConnectedSpace K] [CompactSpace K]
    (q : X → E) (hq : Continuous q) (A : X → K → X)
    (hc : ∀ x, Continuous (A x)) (hu : ∀ x, A x 1 = x)
    (hbase : Continuous (fun z : X × K => q (A z.1 z.2)))
    (htwo : ∀ x, ∃ w, ∀ k, A x k ≠ A w k ∧
      ∀ y, q y = q (A x k) → y = A x k ∨ y = A w k) :
    Continuous (uncurry A) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x,g⟩
  rw [continuousAt_def]
  intro N hN
  obtain ⟨O, hON, hO, hg⟩ := mem_nhds_iff.mp hN
  change A x g ∈ O at hg
  obtain ⟨w, hw⟩ := htwo x
  let graph := fun y : X => range (fun k => (k, A y k))
  have cg : ∀ y, IsCompact (graph y) := fun y =>
    isCompact_range (continuous_id.prodMk (hc y))
  let bad : Set (K × X) := graph w ∪ ({g} ×ˢ Oᶜ)
  have hb : IsClosed bad :=
    (cg w).isClosed.union (isClosed_singleton.prod hO.isClosed_compl)
  have hs : graph x ⊆ badᶜ := by
    rintro _ ⟨k, rfl⟩ (⟨l, h⟩ | ⟨h, hn⟩)
    · obtain ⟨rfl, he⟩ := Prod.mk.inj h
      exact (hw _).1 he.symm
    · change k = g at h
      subst k
      exact hn hg
  obtain ⟨L, hL, hinside, hgood⟩ := exists_compact_between (cg x) hb.isOpen_compl hs
  let D := L \ interior L
  have hD : IsCompact D := hL.diff isOpen_interior
  let W := {a : X × (K × X) | q a.2.2 ≠ q (A a.1 a.2.1)}
  have hW : IsOpen W :=
    (isClosed_eq (hq.comp continuous_snd.snd)
      (hbase.comp (continuous_fst.prodMk continuous_snd.fst))).isOpen_compl
  have hav : {x} ×ˢ D ⊆ W := by
    rintro ⟨y,k,z⟩ ⟨hy,hz⟩ he
    change y = x at hy
    subst y
    rcases (hw k).2 z he with rfl | rfl
    · exact hz.2 (hinside ⟨k,rfl⟩)
    · exact hgood hz.1 (Or.inl ⟨k,rfl⟩)
  obtain ⟨U,T,hU,_,hxU,hDT,hUT⟩ := generalized_tube_lemma isCompact_singleton hD hW hav
  have stay (y : X) (hy : y ∈ U) (h1 : ((1 : K),y) ∈ interior L) (k : K) :
      (k,A y k) ∈ L := by
    let f := fun a => (a,A y a)
    have cf : Continuous f := continuous_id.prodMk (hc y)
    have eq : f ⁻¹' L = f ⁻¹' interior L := by
      refine Subset.antisymm (fun a ha => ?_) (preimage_mono interior_subset)
      by_contra hh
      exact hUT (show (y,f a) ∈ U ×ˢ T from ⟨hy,hDT ⟨ha,hh⟩⟩) rfl
    have hcl : IsClopen (f ⁻¹' L) :=
      ⟨hL.isClosed.preimage cf, by rw [eq]; exact isOpen_interior.preimage cf⟩
    have hmem : f 1 ∈ L := by
      simpa [f,hu] using (interior_subset h1 : ((1 : K),y) ∈ L)
    change k ∈ f ⁻¹' L
    rw [hcl.eq_univ ⟨1,hmem⟩]
    trivial
  let C := Prod.fst '' (L ∩ (univ ×ˢ Oᶜ))
  have hC : IsClosed C :=
    ((hL.inter_right (isClosed_univ.prod hO.isClosed_compl)).image continuous_fst).isClosed
  have hgC : g ∈ Cᶜ := by
    rintro ⟨⟨k,z⟩,⟨hLz,_,hz⟩,he⟩
    exact hgood hLz (Or.inr ⟨he,hz⟩)
  have h1 : ((1 : K), x) ∈ interior L := hinside ⟨1, by simp [hu]⟩
  have hcx : Continuous (fun a : X × K => ((1 : K),a.1)) :=
    continuous_const.prodMk continuous_fst
  change ∀ᶠ a : X × K in 𝓝 (x,g), A a.1 a.2 ∈ N
  filter_upwards [(hU.preimage continuous_fst).mem_nhds (show (x,g) ∈ _ from hxU rfl),
    (isOpen_interior.preimage hcx).mem_nhds (show (x,g) ∈ _ from h1),
    (hC.isOpen_compl.preimage continuous_snd).mem_nhds (show (x,g) ∈ _ from hgC)]
    with a ha ha1 haC
  apply hON
  by_contra hn
  exact haC ⟨(a.2,A a.1 a.2), ⟨stay a.1 ha ha1 a.2, trivial, hn⟩, rfl⟩

/- 紧群的自由传递作用配上任意局部截面即可得到等变丛图。
逆坐标的连续性来自紧因子投影是闭映射。 -/
theorem principal [T2Space X] [CompactSpace K] (r : X → B)
    (hr : BundleWith r K) (A : X → K → X)
    (hc : Continuous (uncurry A)) (hu : ∀ x, A x 1 = x)
    (hm : ∀ x a b, A (A x a) b = A x (a * b))
    (hp : ∀ x a, r (A x a) = r x)
    (hi : ∀ x, Injective (A x))
    (ht : ∀ x y, r y = r x → ∃ k, A x k = y) : Principal r A := by
  classical
  refine ⟨hr.1, hc, hu, hm, hp, ?_⟩
  intro b
  obtain ⟨U, ho, hb, t, ht'⟩ := hr.2 b
  let s : U → X := fun u => (t (u,1)).val
  have cs : Continuous s :=
    continuous_subtype_val.comp (t.continuous.comp (continuous_id.prodMk continuous_const))
  have hs : ∀ u : U, r (s u) = u.val := fun u => ht' (u,1)
  let D := r ⁻¹' U
  let d : D → U := fun x => ⟨r x.val, x.property⟩
  have cd : Continuous d := (hr.1.comp continuous_subtype_val).subtype_mk _
  choose a ha using fun x : D => ht (s (d x)) x.val (hs (d x)).symm
  have ca : Continuous a := by
    rw [continuous_iff_isClosed]
    intro C hC
    let L := {z : D × K | A (s (d z.1)) z.2 = z.1.val} ∩ (univ ×ˢ C)
    have hL : IsClosed L :=
      (isClosed_eq (hc.comp (((cs.comp cd).comp continuous_fst).prodMk continuous_snd))
        (continuous_subtype_val.comp continuous_fst)).inter (isClosed_univ.prod hC)
    have eq : a ⁻¹' C = Prod.fst '' L := by
      ext x
      constructor
      · intro hx
        exact ⟨(x,a x), ⟨ha x, trivial, hx⟩, rfl⟩
      · rintro ⟨⟨y,k⟩,⟨hy,_,hk⟩,he⟩
        change y = x at he
        subst y
        have e : a x = k := hi _ ((ha x).trans hy.symm)
        exact show a x ∈ C from e.symm ▸ hk
    rw [eq]
    exact isClosedMap_fst_of_compactSpace _ hL
  let c : X → K := fun x => if h : x ∈ D then a ⟨x,h⟩ else 1
  have eq : ∀ x : D, c x.val = a x := fun x => dif_pos x.property
  refine ⟨U,ho,hb,s,cs,hs,c,continuousOn_iff_continuous_domRestrict.mpr
    (ca.congr fun x => (eq x).symm), ?_, ?_⟩
  · intro u k
    have hku : r (A (s u) k) = u.val := (hp _ _).trans (hs u)
    let z : D := ⟨A (s u) k, show r (A (s u) k) ∈ U from hku.symm ▸ u.property⟩
    have hz : d z = u := Subtype.ext hku
    have h := ha z
    rw [hz] at h
    exact (eq z).trans (hi (s u) h)
  · intro x hx
    rw [eq ⟨x,hx⟩]
    exact ha ⟨x,hx⟩

variable {p : E → B} {q : X → E}

/-- 连通定义域上，两个在同一纤维中起点相同的提升必相等。 -/
theorem lift_unique [ConnectedSpace K] (H : FlagCover p q K)
    {f g : K → X} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ a, q (f a) = q (g a)) (h0 : f 1 = g 1)
    (hfix : ∀ a, p (q (f a)) = p (q (f 1))) : f = g := by
  let b := p (q (f 1))
  let u : K → Fib (p ∘ q) b := fun a => ⟨f a, hfix a⟩
  let v : K → Fib (p ∘ q) b := fun a =>
    ⟨g a, (congrArg p (h a).symm).trans (hfix a)⟩
  have hu : Continuous u := hf.subtype_mk _
  have hv : Continuous v := hg.subtype_mk _
  have he : u = v := (H.2.2 b).2.1.eq_of_comp_eq hu hv
    (funext fun a => Subtype.ext (h a)) 1 (Subtype.ext h0)
  exact funext fun a => congrArg Subtype.val (congrFun he a)

omit [Group K] in
/-- 逐纤维的二重性也给出总空间上每个点恰有两个原像。 -/
theorem two (H : FlagCover p q K) (x : X) :
    ∃ w, x ≠ w ∧ q w = q x ∧ ∀ y, q y = q x → y = x ∨ y = w := by
  let b := p (q x)
  obtain ⟨u,v,huv,h⟩ := (H.2.2 b).2.2 ⟨q x,rfl⟩
  have hpair (y : X) (hy : q y = q x) : y = u.val ∨ y = v.val :=
    ((h ⟨y, congrArg p hy⟩).mp (Subtype.ext hy)).imp
      (congrArg Subtype.val) (congrArg Subtype.val)
  have hne : u.val ≠ v.val := fun e => huv (Subtype.ext e)
  rcases hpair x rfl with hx|hx
  · refine ⟨v.val, hx.symm ▸ hne, congrArg Subtype.val ((h v).mpr (.inr rfl)), ?_⟩
    exact fun y hy => (hpair y hy).imp_left fun e => e.trans hx.symm
  · refine ⟨u.val, hx.symm ▸ hne.symm, congrArg Subtype.val ((h u).mpr (.inl rfl)), ?_⟩
    exact fun y hy => (hpair y hy).symm.imp_left fun e => e.trans hx.symm

variable {n : ℕ} [IsTopologicalGroup K] {ρ : K →* Rot n}

/-- 以 x 为单位元的像选择轨道参数。这里只选择单个纤维的覆盖同构。 -/
theorem orbit (H : FlagCover p q K) (S : SpinModel ρ)
    (R : E → Rot n → E) (h1 : ∀ e, R e 1 = e)
    (ho : ∀ e, ∃ t : Rot n ≃ₜ Fib p (p e), ∀ a, (t a).val = R e a) (x : X) :
    ∃ f : K → X, Continuous f ∧ f 1 = x ∧
      (∀ k, q (f k) = R (q x) (ρ k)) ∧
      (∀ k, p (q (f k)) = p (q x)) ∧ Injective f ∧
      ∀ y, p (q y) = p (q x) → ∃ k, f k = y := by
  let b := p (q x)
  obtain ⟨t, ht⟩ := ho (q x)
  let φ := onFibre p q b
  let _ : ConnectedSpace (Fib (p ∘ q) b) := (H.2.2 b).1
  have hd : DoubleCover (t.symm ∘ φ) := by
    refine ⟨(H.2.2 b).2.1.homeomorph_comp t.symm, ?_⟩
    intro a
    obtain ⟨u,v,hne,h⟩ := (H.2.2 b).2.2 (t a)
    refine ⟨u,v,hne,fun y => ?_⟩
    change t.symm (φ y) = a ↔ _
    rw [t.symm_apply_eq]
    exact h y
  obtain ⟨i,hi⟩ := S.unique _ _ hd
  have hq (k : K) : q (i k).val = R (q x) (ρ k) := by
    have e : φ (i k) = t (ρ k) := t.symm_apply_eq.mp (hi k)
    exact (congrArg Subtype.val e).trans (ht _)
  let z : Fib (p ∘ q) b := ⟨x,rfl⟩
  let a := i.symm z
  have ha : i a = z := i.apply_symm_apply z
  have hρ : ρ a = 1 := by
    apply t.injective
    apply Subtype.ext
    rw [ht, ht, h1, ← hq, ha]
  refine ⟨fun k => (i (a*k)).val, continuous_subtype_val.comp
    (i.continuous.comp (continuous_const.mul continuous_id)), ?_, ?_,
    fun k => (i (a*k)).property, ?_, ?_⟩
  · simp only [mul_one, ha]; rfl
  · intro k
    rw [hq, map_mul, hρ, one_mul]
  · exact fun k l e => mul_left_cancel (i.injective (Subtype.ext e))
  · intro y hy
    let v : Fib (p ∘ q) b := ⟨y,hy⟩
    refine ⟨a⁻¹ * i.symm v, ?_⟩
    simp only [mul_inv_cancel_left, i.apply_symm_apply]; rfl

/-- 从逐点选取的参数恢复唯一的主丛作用。 -/
theorem recover [T2Space X] [LocallyCompactSpace X] [T2Space E]
    [T2Space K] [CompactSpace K] [ConnectedSpace K]
    (H : FlagCover p q K) (S : SpinModel ρ)
    (R : E → Rot n → E) (hc : Continuous (uncurry R))
    (h1 : ∀ e, R e 1 = e) (hm : ∀ e a b, R (R e a) b = R e (a*b))
    (ho : ∀ e, ∃ t : Rot n ≃ₜ Fib p (p e), ∀ a, (t a).val = R e a) :
    ∃! A : X → K → X, Principal (p ∘ q) A ∧ ∀ z k, q (A z k) = R (q z) (ρ k) := by
  choose A cA uA eA pA iA tA using orbit H S R h1 ho
  have mA : ∀ x a b, A (A x a) b = A x (a*b) := by
    intro x a
    have e : A (A x a) = fun b => A x (a*b) := by
      refine lift_unique H (f := A (A x a)) (g := fun b => A x (a*b)) (cA _) ((cA x).comp (continuous_const.mul continuous_id))
        ?_ ?_ ?_
      · intro b
        simp only [eA, hm, map_mul]
      · simp [uA]
      · intro b
        rw [pA, uA]
    exact congrFun e
  have cinv : ∀ x a, A (A x a) a⁻¹ = x := by simp [mA,uA]
  have cbase : Continuous (fun z : X × K => q (A z.1 z.2)) := by
    simp_rw [eA]
    exact hc.comp ((H.2.1.comp continuous_fst).prodMk
      (S.double.1.continuous.comp continuous_snd))
  have c : Continuous (uncurry A) := by
    refine joint q H.2.1 A cA uA cbase ?_
    intro x
    obtain ⟨w,hne,_,ht⟩ := two H x
    refine ⟨w,fun k => ⟨?_,?_⟩⟩
    · intro e
      exact hne ((cinv x k).symm.trans ((congrArg (fun y => A y k⁻¹) e).trans (cinv w k)))
    · intro y hy
      have h : q (A y k⁻¹) = q x := by
        rw [eA, hy, ← eA, cinv]
      rcases ht _ h with h' | h'
      · left
        rw [← h', mA, inv_mul_cancel, uA]
      · right
        rw [← h', mA, inv_mul_cancel, uA]
  refine ⟨A,⟨principal _ H.1 A c uA mA pA iA tA, eA⟩,?_⟩
  rintro D ⟨hD, eD⟩
  funext x
  refine lift_unique H (f := D x) (g := A x) (hD.2.1.comp (continuous_const.prodMk continuous_id)) (cA x)
    (fun a => (eD x a).trans (eA x a).symm) ((hD.2.2.1 x).trans (uA x).symm) ?_
  intro a
  rw [hD.2.2.1]
  exact hD.2.2.2.2.1 x a

open InnerProductSpace Module Bundle
open scoped RealInnerProductSpace Manifold ContDiff

section Linear

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- 归一化的 Gram–Schmidt 保持各级子空间的定向。 -/
theorem gs (b : Basis (Fin n) ℝ W) :
    ∃ c : Basis (Fin n) ℝ W, Orthonormal ℝ c ∧ c.orientation = b.orientation ∧
      ∀ j, 0 < b.repr (c j) j ∧ ∀ i, j < i → b.repr (c j) i = 0 := by
  let v := gramSchmidt ℝ b
  have diag (j : Fin n) : b.repr (v j) j = 1 := by
    have h := congrArg (fun w => b.repr w j) (gramSchmidt_def'' ℝ b j)
    simp only [map_add, map_sum, map_smul, Finsupp.add_apply, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, smul_eq_mul, Basis.repr_self, Finsupp.single_eq_same] at h
    rw [Finset.sum_eq_zero,add_zero] at h
    · exact h.symm
    · intro i hi
      rw [gramSchmidt_triangular (Finset.mem_Iio.mp hi) b, mul_zero]
  let c : Basis (Fin n) ℝ W :=
    Basis.mk (gramSchmidtNormed_linearIndependent b.linearIndependent)
      (by rw [span_gramSchmidtNormed_range, span_gramSchmidt, b.span_eq])
  have ec : ⇑c = gramSchmidtNormed ℝ b := Basis.coe_mk _ _
  have pos (j : Fin n) : 0 < b.repr (c j) j := by
    rw [ec, gramSchmidtNormed, map_smul, Finsupp.smul_apply, smul_eq_mul, diag, mul_one]
    exact inv_pos.mpr (norm_pos_iff.mpr (gramSchmidt_ne_zero _ b.linearIndependent))
  have tri (j i : Fin n) (h : j < i) : b.repr (c j) i = 0 := by
    rw [ec, gramSchmidtNormed, map_smul, Finsupp.smul_apply, gramSchmidt_triangular h b,
      smul_zero]
  refine ⟨c, ?_, ?_, fun j => ⟨pos j,tri j⟩⟩
  · rw [ec]
    exact gramSchmidtNormed_orthonormal b.linearIndependent
  · symm
    rw [Basis.orientation_eq_iff_det_pos, Basis.det_apply,
      Matrix.det_of_isUpperTriangular (show (b.toMatrix c).IsUpperTriangular from
        fun i j h => tri j i h)]
    exact Finset.prod_pos fun j _ => pos j

theorem rigid (b c : Basis (Fin n) ℝ W) (hb : Orthonormal ℝ b) (hc : Orthonormal ℝ c)
    (h : ∀ j, 0 < b.repr (c j) j ∧ ∀ i, j < i → b.repr (c j) i = 0)
    (h' : ∀ j, 0 < c.repr (b j) j ∧ ∀ i, j < i → c.repr (b j) i = 0) : b = c := by
  have coord (d : Basis (Fin n) ℝ W) (hd : Orthonormal ℝ d) (x : W) (i : Fin n) :
      d.repr x i = ⟪d i, x⟫ := by
    have e := hd.inner_right_fintype (fun j => d.repr x j) i
    rw [d.sum_repr] at e
    exact e.symm
  refine DFunLike.ext _ _ fun j => ?_
  have e : c j = b.repr (c j) j • b j := by
    conv => lhs; rw [← b.sum_repr (c j)]
    apply Fintype.sum_eq_single j
    intro i hij
    rcases lt_or_gt_of_ne hij with lt|lt
    · rw [coord b hb, real_inner_comm, ← coord c hc, (h' i).2 j lt, zero_smul]
    · rw [(h j).2 i lt, zero_smul]
  have hn := congrArg norm e
  rw [hc.1, norm_smul, Real.norm_eq_abs, abs_of_pos (h j).1, hb.1, mul_one] at hn
  rw [hn.symm, one_smul] at e
  exact e.symm

end Linear

/-- 紧纤维丛到同底 Hausdorff 丛的连续丛映射为闭映射。 -/
theorem closed_bundle_map {P G : Type} [TopologicalSpace P] [TopologicalSpace G]
    [CompactSpace G] [T2Space E] {r : P → B} (hr : BundleWith r G)
    (p : E → B) (cp : Continuous p) (f : P → E) (cf : Continuous f)
    (cover : ∀ z, p (f z) = r z) : IsClosedMap f := by
  intro C hC
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro y hy
  obtain ⟨U,ho,hu,t,ht⟩ := hr.2 (p y)
  let D := p ⁻¹' U
  let d : D → U := fun z => ⟨p z.val,z.property⟩
  have cd : Continuous d := (cp.comp continuous_subtype_val).subtype_mk _
  let a : D × G → P := fun z => (t (d z.1,z.2)).val
  have ca : Continuous a := continuous_subtype_val.comp
    (t.continuous.comp ((cd.comp continuous_fst).prodMk continuous_snd))
  let L := (a ⁻¹' C) ∩ {z : D × G | f (a z) = z.1.val}
  have hL : IsClosed L := (hC.preimage ca).inter (isClosed_eq (cf.comp ca)
    (continuous_subtype_val.comp continuous_fst))
  have hclosed := isClosedMap_fst_of_compactSpace L hL
  refine ⟨Subtype.val '' (Prod.fst '' L)ᶜ, ?_,
    (ho.preimage cp).isOpenMap_subtype_val _ hclosed.isOpen_compl,
    ⟨⟨y,hu⟩,?_,rfl⟩⟩
  · rintro _ ⟨z,hz,rfl⟩ ⟨u,huC,huZ⟩
    have e : r u = (d z).val := (cover u).symm.trans (congrArg p huZ)
    let w : (r ⁻¹' U) := ⟨u,show r u ∈ U from e.symm ▸ (d z).property⟩
    obtain ⟨⟨b,k⟩,hk⟩ := t.surjective w
    have he : b = d z := by
      apply Subtype.ext
      change (b,k).1 = (d z).val
      rw [← ht (b,k),hk]
      exact e
    subst b
    have eq : a (z,k) = u := congrArg Subtype.val hk
    exact hz ⟨(z,k),⟨show a (z,k) ∈ C from eq.symm ▸ huC, (congrArg f eq).trans huZ⟩,rfl⟩
  · rintro ⟨z,⟨hz,he⟩,hz'⟩
    exact hy ⟨a z,hz,he.trans (congrArg Subtype.val hz')⟩

section Geometry

variable {M P : Type} [TopologicalSpace M] [ChartedSpace (V n) M]
  [IsManifold 𝓘(ℝ, V n) ∞ M] [TopologicalSpace P]
  {o : ∀ x : M, Orientation ℝ (Tx n x) (Fin n)} {projB : E → M}
  {g : MetricData n M}

/-- 适配各级定向的正交单位标架存在且唯一。 -/
theorem adapted (F : Flags o projB) (g : MetricData n M) (y : E) :
    ∃! u : Σ x, Pos o x, UnitFrame o g u ∧ F.flag u.1 u.2 = y := by
  let _ : RiemannianBundle (Tx n (B := M)) := ⟨g.toRiemannianMetric⟩
  obtain ⟨b,hb⟩ := F.onto y
  obtain ⟨c,hc,he,ht⟩ := gs b.val
  let a : Pos o (projB y) := ⟨c,he.trans b.property⟩
  have ha : F.flag (projB y) a = y := ((F.same _ b a).mpr ht).symm.trans hb
  refine ⟨⟨projB y,a⟩, ⟨orthonormal_iff_ite.mp hc, ha⟩, ?_⟩
  rintro ⟨x,d⟩ ⟨hd,hy⟩
  have eq : x = projB y := (F.base_eq x d).symm.trans (congrArg projB hy)
  subst x
  change F.flag (projB y) d = y at hy
  have od : Orthonormal ℝ d.val := orthonormal_iff_ite.mpr hd
  have h : d.val = a.val := rigid d.val a.val od hc
    ((F.same _ d a).mp (hy.trans ha.symm)) ((F.same _ a d).mp (ha.trans hy.symm))
  exact congrArg (fun u : Pos o (projB y) => Sigma.mk (β := Pos o) (projB y) u) (Subtype.ext h)

/-- 由旗的商拓扑和正交标架丛的紧纤维性得到典范同胚。 -/
theorem identify [T2Space E] [CompactSpace (Rot n)] (F : Flags o projB)
    (I : OrthoFrames o g P) :
    ∃ e : P ≃ₜ E, ∀ z, e z = F.flag (I.frame z).1 (I.frame z).2 := by
  let _ := TopologicalSpace.induced (columns o) inferInstance
  let f := fun z => F.flag (I.frame z).1 (I.frame z).2
  have cf : Continuous f := F.quotient.continuous.comp
    (show Continuous I.frame from continuous_induced_rng.mpr I.topology.continuous)
  have hf : IsClosedMap f := closed_bundle_map I.bundle projB F.bundle.1 f cf
    (fun z => F.base_eq _ _)
  have hi : Injective f := by
    intro z w h
    apply I.faithful
    exact (adapted F g (f w)).unique
      ⟨(I.image _).mp ⟨z,rfl⟩,h⟩ ⟨(I.image _).mp ⟨w,rfl⟩,rfl⟩
  have hs : Surjective f := by
    intro y
    obtain ⟨u,⟨hu,hy⟩,_⟩ := adapted F g y
    obtain ⟨z,rfl⟩ := (I.image u).mpr hu
    exact ⟨z,hy⟩
  exact ⟨(Equiv.ofBijective f ⟨hi,hs⟩).toHomeomorphOfContinuousClosed cf hf,fun _ => rfl⟩

end Geometry

omit [IsTopologicalGroup K] in
/-- 由主丛作用得到连续的换页映射。这里证明总空间上的覆盖性，
输入并未要求丛映射在底空间方向上已有相容的覆盖图。 -/
theorem total [T2Space X] [T2Space E] [CompactSpace K]
    (H : FlagCover p q K) (cp : Continuous p) (S : SpinModel ρ)
    (A : X → K → X) (hA : Principal (p ∘ q) A)
    (hk : ∀ x k, ρ k = 1 → q (A x k) = q x) : DoubleCover q := by
  have hs : Surjective q := by
    intro y
    obtain ⟨u,v,_,hu⟩ := (H.2.2 (p y)).2.2 ⟨y,rfl⟩
    exact ⟨u.val,congrArg Subtype.val ((hu u).mpr (.inl rfl))⟩
  obtain ⟨k, kne, ke⟩ : ∃ k : K, k ≠ 1 ∧ ρ k = 1 := by
    obtain ⟨a,b,hn,h⟩ := S.double.2 1
    by_cases he : a = 1
    · exact ⟨b,he ▸ hn.symm,(h b).mpr (.inr rfl)⟩
    · exact ⟨a,he,(h a).mpr (.inl rfl)⟩
  let τ := fun x => A x k
  have ct : Continuous τ := hA.2.1.comp (continuous_id.prodMk continuous_const)
  have nt (x : X) : x ≠ τ x := by
    obtain ⟨U,_,hx,s,_,_,c,_,hc,hr⟩ := hA.2.2.2.2.2 ((p ∘ q) x)
    have e : A x k = A (s ⟨(p ∘ q) x,hx⟩) (c x * k) :=
      (congrArg (fun z => A z k) (hr x hx).symm).trans (hA.2.2.2.1 _ _ _)
    intro he
    have h : c x = c x * k := (congrArg c (he.trans e)).trans (hc _ _)
    exact kne (mul_left_cancel (h.symm.trans (mul_one (c x)).symm))
  have pair (x y : X) : q y = q x ↔ y = x ∨ y = τ x := by
    obtain ⟨w,_,_,hw⟩ := two H x
    have e := hk x k ke
    have hw' : τ x = w := (hw (τ x) e).resolve_left (nt x).symm
    constructor
    · intro h
      rw [hw']
      exact hw _ h
    · rintro (rfl|rfl)
      · rfl
      · exact e
  have closed : IsClosedMap q := closed_bundle_map H.1 p cp q H.2.1 (fun _ => rfl)
  have op : IsOpenMap q := by
    intro U ho
    have eq : q ⁻¹' (q '' U) = U ∪ τ ⁻¹' U := by
      ext x
      constructor
      · rintro ⟨y,hy,h⟩
        rcases (pair x y).mp h with rfl|rfl
        · exact Or.inl hy
        · exact Or.inr hy
      · rintro (h|h)
        · exact ⟨x,h,rfl⟩
        · exact ⟨τ x,h,hk x k ke⟩
    rw [← (closed.isQuotientMap H.2.1 hs).isOpen_preimage, eq]
    exact ho.union (ho.preimage ct)
  have localH : IsLocalHomeomorph q := by
    rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
    intro x
    obtain ⟨U,V,hu,hv,hx,ht,hd⟩ := t2_separation (nt x)
    have ho := hu.inter (hv.preimage ct)
    refine ⟨_, ho.mem_nhds ⟨hx,ht⟩, .of_continuous_injective_isOpenMap
      (H.2.1.comp continuous_subtype_val) ?_ (op.comp ho.isOpenMap_subtype_val)⟩
    intro a b he
    apply Subtype.ext
    exact ((pair b.val a.val).mp he).resolve_right fun e =>
      Set.disjoint_left.mp hd a.property.1 (e.symm ▸ b.property.2)
  refine ⟨isCoveringMap_iff_isCoveringMapOn_univ.mpr
    (closed.isCoveringMapOn_of_isLocalHomeomorphOn ?_ localH.isLocalHomeomorphOn),?_⟩
  · intro y _
    obtain ⟨x,rfl⟩ := hs y
    exact (Set.finite_singleton (τ x) |>.insert x).subset fun z hz => (pair x z).mp hz
  · intro y
    obtain ⟨x,rfl⟩ := hs y
    exact ⟨x,τ x,nt x,pair x⟩

end FlagSpinProof

open FlagSpinProof

theorem OMA.solution : type_of% @OMA.S_mo_352639_c2.main := by
  intro n _ B _ _ _ _ _ o Y _ _ p F S _ _ _ _ _ _ ρ hρ Z _ _ _ q H g P _ I
  have surj : Surjective ρ := by
    intro a
    obtain ⟨u,v,_,h⟩ := hρ.double.2 a
    exact ⟨u,(h u).mpr (.inl rfl)⟩
  let _ : CompactSpace (Rot n) :=
    isCompact_univ_iff.mp (surj.range_eq ▸ isCompact_range hρ.double.1.continuous)
  obtain ⟨e,he⟩ := identify F I
  refine ⟨e,he,?_⟩
  have pe (z : P) : p (e z) = (I.frame z).1 := by rw [he, F.base_eq]
  let R := fun (y : Y) a => e (I.act (e.symm y) a)
  have cR : Continuous (uncurry R) :=
    e.continuous.comp (I.continuous_act.comp
      ((e.symm.continuous.comp continuous_fst).prodMk continuous_snd))
  have uR : ∀ y, R y 1 = y := by simp [R,I.unit]
  have mR : ∀ y a b, R (R y a) b = R y (a*b) := by simp [R,I.mul]
  have oR (y : Y) : ∃ t : Rot n ≃ₜ Fib p (p y), ∀ a, (t a).val = R y a := by
    obtain ⟨t,ht⟩ := I.orbit (e.symm y)
    have h : (I.frame (e.symm y)).1 = p y := by rw [← pe,e.apply_symm_apply]
    let i : Fib (fun z => (I.frame z).1) (I.frame (e.symm y)).1 ≃ₜ Fib p (p y) :=
      e.subtype (fun z => by simp only [pe,h])
    refine ⟨t.trans i,fun a => ?_⟩
    exact congrArg e (ht a)
  obtain ⟨A,⟨hA,hq⟩,huniq⟩ := recover H hρ R cR uR mR oR
  have dq := total H F.bundle.1 hρ A hA (by
    intro x k hk
    rw [hq,hk,uR])
  refine ⟨dq,A,⟨hA,fun z k => e.symm_apply_eq.mpr (hq z k)⟩,?_⟩
  rintro D ⟨hD,hqD⟩
  exact huniq D ⟨hD,fun z k => e.symm_apply_eq.mp (hqD z k)⟩
