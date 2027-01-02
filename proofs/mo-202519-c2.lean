import OMAStatements.S_mo_202519_c2

open Set Topology TopologicalSpace OMA.S_mo_202519_c2
namespace BranchedIntersection

variable {D E X Y : Type} [TopologicalSpace D] [TopologicalSpace E]
  [TopologicalSpace X] [TopologicalSpace Y]

/- 若在开集 U 内另有同像点，则附近各点也有这一性质。 -/
private def collision (f : D → E) (U : Set D) : Set D :=
  {x | ∃ y ∈ U, y ≠ x ∧ f y = f x}

private theorem collision_open [T2Space D] {f : D → E} (hc : Continuous f)
    (ho : IsOpenMap f) {U : Set D} (hU : IsOpen U) : IsOpen (collision f U) := by
  refine isOpen_iff_forall_mem_open.mpr ?_
  rintro x ⟨y, hy, hne, he⟩
  obtain ⟨V, W, hv, hw, hyv, hxw, hd⟩ := t2_separation hne
  refine ⟨W ∩ f ⁻¹' (f '' (U ∩ V)), ?_, hw.inter ((ho _ (hU.inter hv)).preimage hc),
    hxw, y, ⟨hy, hyv⟩, he⟩
  rintro z ⟨hz, w, ⟨hwu, hwv⟩, heq⟩
  exact ⟨w, hwu, fun h => disjoint_left.mp hd hwv (h.symm ▸ hz), heq⟩

/- 用两层基开集夹住每个点，使去掉碰撞点后剩下的是紧集。 -/
private theorem pieces [T2Space D] [RegularSpace D] [SecondCountableTopology D]
    {f : D → E} (hc : Continuous f) (ho : IsOpenMap f)
    (hd : ∀ y, IsDiscrete (f ⁻¹' {y})) {K : Set D} (hk : IsCompact K) :
    ∃ (I : Type) (_ : Countable I) (s : I → Set D),
      (∀ i, IsCompact (s i) ∧ s i ⊆ K ∧ InjOn f (s i)) ∧
      (∀ x ∈ K, ∃ i, x ∈ s i) := by
  let I := {p : countableBasis D × countableBasis D // closure p.1.val ⊆ p.2.val}
  let s : I → Set D := fun i => (K ∩ closure i.val.1.val) \ collision f i.val.2.val
  refine ⟨I, inferInstance, s, ?_, ?_⟩
  · intro i
    have hu := isOpen_of_mem_countableBasis i.val.2.property
    refine ⟨(hk.inter_right isClosed_closure).diff (collision_open hc ho hu),
      fun _ h => h.1.1, ?_⟩
    intro x hx y hy he
    by_contra hne
    exact hx.2 ⟨y, i.property hy.1.2, Ne.symm hne, he.symm⟩
  · intro x hx
    obtain ⟨U, hu, he⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp (hd (f x)) x rfl
    have hxu : x ∈ U := (show x ∈ U ∩ f ⁻¹' {f x} by rw [he]; exact rfl).1
    obtain ⟨V, hv, hxv, hvu⟩ := (isBasis_countableBasis D).exists_closure_subset (hu.mem_nhds hxu)
    obtain ⟨W, hw, hxw, hwv⟩ := (isBasis_countableBasis D).exists_closure_subset
      ((isOpen_of_mem_countableBasis hv).mem_nhds hxv)
    refine ⟨⟨(⟨W, hw⟩, ⟨V, hv⟩), hwv⟩, ⟨hx, subset_closure hxw⟩, ?_⟩
    rintro ⟨y, hy, hn, heq⟩
    have h : y ∈ U ∩ f ⁻¹' {f x} := ⟨hvu (subset_closure hy), heq⟩
    rw [he] at h
    exact hn h

/- 两个空间由同一族紧片分别嵌入并覆盖。两侧的片之间可以有不同的交叠。 -/
private def commonCover (D X Y : Type) [TopologicalSpace D] [TopologicalSpace X]
    [TopologicalSpace Y] : Prop :=
  ∃ (I : Type) (_ : Countable I) (s : I → Set D)
    (a : ∀ i, s i → X) (b : ∀ i, s i → Y),
    (∀ i, IsCompact (s i)) ∧
    (∀ i, IsClosedEmbedding (a i)) ∧ (∀ i, IsClosedEmbedding (b i)) ∧
    (∀ x, ∃ i z, a i z = x) ∧ (∀ y, ∃ i z, b i z = y)

private theorem commonCover.symm (h : commonCover D X Y) : commonCover D Y X := by
  obtain ⟨I, hi, s, a, b, hs, ha, hb, hax, hby⟩ := h
  exact ⟨I, hi, s, b, a, hs, hb, ha, hby, hax⟩

private theorem cover_image [T2Space D] [RegularSpace D] [SecondCountableTopology D]
    [T2Space E] {f : D → E} (hc : Continuous f) (ho : IsOpenMap f)
    (hd : ∀ y, IsDiscrete (f ⁻¹' {y})) {K : Set D} (hk : IsCompact K) :
    commonCover D K (f '' K) := by
  obtain ⟨I, hi, s, hs, hall⟩ := pieces hc ho hd hk
  let a : ∀ i, s i → K := fun i z => ⟨z.val, (hs i).2.1 z.property⟩
  let b : ∀ i, s i → (f '' K) :=
    fun i z => ⟨f z.val, z.val, (hs i).2.1 z.property, rfl⟩
  refine ⟨I, hi, s, a, b, fun i => (hs i).1, ?_, ?_, ?_, ?_⟩
  · intro i
    let _ := isCompact_iff_compactSpace.mp (hs i).1
    have c : Continuous (a i) := continuous_subtype_val.subtype_mk _
    exact c.isClosedEmbedding fun _ _ h => Subtype.ext (congrArg (fun z : K => z.val) h)
  · intro i
    let _ := isCompact_iff_compactSpace.mp (hs i).1
    have c : Continuous (b i) := (hc.comp continuous_subtype_val).subtype_mk _
    exact c.isClosedEmbedding fun x y h =>
      Subtype.ext ((hs i).2.2 x.property y.property (congrArg Subtype.val h))
  · rintro ⟨x, hx⟩
    obtain ⟨i, h⟩ := hall x hx
    exact ⟨i, ⟨x, h⟩, rfl⟩
  · rintro ⟨_, x, hx, rfl⟩
    obtain ⟨i, h⟩ := hall x hx
    exact ⟨i, ⟨x, h⟩, rfl⟩

private abbrev Maps (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (k : ℕ) :=
  C(X, Fin k → ℝ) × C(Y, Fin k → ℝ)

private def apart (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (k : ℕ) :
    Set (Maps X Y k) :=
  {p | ∃ x y, p.1 x = p.2 y}ᶜ

variable {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]
  [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
  [CompactSpace P] [T2Space P] [CompactSpace Q] [T2Space Q]

/- 由紧性，相交的映射对构成闭集。 -/
omit [T2Space X] [T2Space Y] in
private theorem apart_open (k : ℕ) : IsOpen (apart X Y k) := by
  let S : Set (Maps X Y k × (X × Y)) := {z | z.1.1 z.2.1 = z.1.2 z.2.2}
  have hS : IsClosed S :=
    isClosed_eq (continuous_fst.fst.eval continuous_snd.fst)
      (continuous_fst.snd.eval continuous_snd.snd)
  have he : apart X Y k = (Prod.fst '' S)ᶜ := by
    ext p
    apply not_congr
    constructor
    · rintro ⟨x, y, h⟩
      exact ⟨(p, x, y), h, rfl⟩
    · rintro ⟨⟨_, x, y⟩, h, rfl⟩
      exact ⟨x, y, h⟩
  rw [he]
  exact (isClosedMap_fst_of_compactSpace _ hS).isOpen_compl

/- Tietze 延拓给出满射，Banach 开映射定理保证限制算子是开映射。 -/
private def restrictPair (k : ℕ) (a : P → X) (b : Q → Y)
    (ha : IsClosedEmbedding a) (hb : IsClosedEmbedding b) : Maps X Y k → Maps P Q k :=
  Prod.map (ContinuousMap.compCLM ℝ (Fin k → ℝ) ⟨a, ha.continuous⟩)
    (ContinuousMap.compCLM ℝ (Fin k → ℝ) ⟨b, hb.continuous⟩)

private theorem restriction (k : ℕ) {a : P → X} {b : Q → Y}
    (ha : IsClosedEmbedding a) (hb : IsClosedEmbedding b) :
    IsOpenQuotientMap (restrictPair k a b ha hb) := by
  let A := ContinuousMap.compCLM ℝ (Fin k → ℝ) ⟨a, ha.continuous⟩
  let B := ContinuousMap.compCLM ℝ (Fin k → ℝ) ⟨b, hb.continuous⟩
  have hA : Function.Surjective A := fun g => ContinuousMap.exists_extension ha g
  have hB : Function.Surjective B := fun g => ContinuousMap.exists_extension hb g
  exact ⟨hA.prodMap hB, A.continuous.prodMap B.continuous,
    (A.isOpenMap hA).prodMap (B.isOpenMap hB)⟩

private theorem dense_restrict {k : ℕ} (h : Dense (apart X Y k)) {a : P → X} {b : Q → Y}
    (ha : IsClosedEmbedding a) (hb : IsClosedEmbedding b) : Dense (apart P Q k) := by
  have r := restriction k ha hb
  apply r.surjective.denseRange.dense_of_mapsTo r.continuous h
  rintro p hp ⟨x, y, he⟩
  exact hp ⟨a x, b y, he⟩

/- 每对紧片上可稠密地避开相交。将这些开稠密条件拉回后，利用
   Baire 定理一次满足全部条件，因而在整个空间上也可稠密地避开相交。 -/
private theorem transfer [T2Space D] {k : ℕ}
    (h₁ : commonCover D X P) (h₂ : commonCover D Y Q)
    (h : Dense (apart X Y k)) : Dense (apart P Q k) := by
  obtain ⟨I, hi, s, a, c, hs, ha, hc, _, hcp⟩ := h₁
  obtain ⟨J, hj, t, b, d, ht, hb, hd, _, hdq⟩ := h₂
  let _ : ∀ i, CompactSpace (s i) := fun i => isCompact_iff_compactSpace.mp (hs i)
  let _ : ∀ j, CompactSpace (t j) := fun j => isCompact_iff_compactSpace.mp (ht j)
  let U : I × J → Set (Maps P Q k) := fun z =>
    restrictPair k (c z.1) (d z.2) (hc z.1) (hd z.2) ⁻¹' apart (s z.1) (t z.2) k
  have hU : ∀ z, IsOpen (U z) := fun z =>
    (apart_open k).preimage (restriction k (hc z.1) (hd z.2)).continuous
  have hD : ∀ z, Dense (U z) := fun z =>
    (dense_restrict h (ha z.1) (hb z.2)).preimage (restriction k (hc z.1) (hd z.2)).isOpenMap
  apply (dense_iInter_of_isOpen hU hD).mono
  rintro p hp ⟨x, y, he⟩
  obtain ⟨i, u, rfl⟩ := hcp x
  obtain ⟨j, v, rfl⟩ := hdq y
  exact (mem_iInter.mp hp (i, j)) ⟨u, v, he⟩

private theorem invariant [T2Space D] (h₁ : commonCover D X P) (h₂ : commonCover D Y Q) :
    stableIntersections X Y = stableIntersections P Q := by
  ext k
  simp only [stableIntersections, mem_ofPred_eq, ne_eq, interior_eq_empty_iff_dense_compl]
  exact not_congr ⟨transfer h₁ h₂, transfer h₁.symm h₂.symm⟩

end BranchedIntersection

open BranchedIntersection

theorem OMA.solution : type_of% @OMA.S_mo_202519_c2.main := by
  intro n Ω _ _ f hc ho hd A B hA hB
  let _ := isCompact_iff_compactSpace.mp hA
  let _ := isCompact_iff_compactSpace.mp hB
  let _ := isCompact_iff_compactSpace.mp (hA.image hc)
  let _ := isCompact_iff_compactSpace.mp (hB.image hc)
  exact invariant (cover_image hc ho hd hA) (cover_image hc ho hd hB)
