import OMAStatements.S_mo_149634_c2

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal
open OMA.S_mo_149634_c2

namespace CommonLift

variable {I X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {p : I → Y → X} {μ : Measure X}

/- 每种出现的隶属模式只保留一个代表点，赋予该模式的全部质量。 -/
private theorem compress (ν : Measure X) (A : Set (Event X)) (hA : A.Finite) (j : X → Y) :
    ∃ ρ : Measure Y, Atomic ρ ∧ ρ univ = ν univ ∧
      ∀ s ∈ A, ∀ U : Set Y, MeasurableSet U → j ⁻¹' U = s.val → ρ U = ν s.val := by
  classical
  have : Finite A := hA
  let c : X → A → Bool := fun y s => if y ∈ s.val.val then true else false
  have hc : Measurable c := measurable_pi_lambda _ fun s =>
    Measurable.ite (p := fun y => y ∈ s.val.val) s.val.property measurable_const measurable_const
  let d := rangeFactorization c
  have hd : Measurable d := hc.rangeFactorization
  let k : range c → X := fun a => a.property.choose
  let g := j ∘ k
  have hg : Measurable g := measurable_of_finite _
  have hcg (a : range c) : c (k a) = a.val := a.property.choose_spec
  let τ := ν.map d
  refine ⟨τ.map g, ?_, ?_, ?_⟩
  · refine ⟨range c, inferInstance, g, fun a => τ {a}, ?_⟩
    calc
      τ.map g = (Measure.sum fun a => τ {a} • Measure.dirac a).map g :=
        congrArg (Measure.map g) τ.sum_smul_dirac.symm
      _ = _ := by rw [Measure.map_sum hg.aemeasurable]; simp only [Measure.map_smul,
        Measure.map_dirac' hg]
  · rw [Measure.map_apply hg MeasurableSet.univ, preimage_univ]
    exact (Measure.map_apply hd MeasurableSet.univ).trans (by rw [preimage_univ])
  · intro s hs U hU hpre
    change ((ν.map d).map g) U = _
    rw [Measure.map_map hg hd, Measure.map_apply (hg.comp hd) hU]
    congr 1
    change (k ∘ d) ⁻¹' (j ⁻¹' U) = s.val
    rw [hpre]
    ext y
    have h : c (k (d y)) ⟨s, hs⟩ = c y ⟨s, hs⟩ := congrFun (hcg (d y)) ⟨s, hs⟩
    simpa [c, Function.comp_def] using h

private theorem sample [Finite I] (hp : ∀ i, Measurable (p i)) {ν : Measure Y}
    (hν : ∀ i, ν.map (p i) = μ) (F : Finset (Event X))
    (A : Set (Event Y)) (hA : A.Finite) :
    ∃ ρ : Measure Y, Atomic ρ ∧ ρ univ = ν univ ∧ Matches p μ F ρ ∧
      ∀ s ∈ A, ρ s.val = ν s.val := by
  let pull : I × F → Event Y := fun u => ⟨p u.1 ⁻¹' u.2.val.val, hp u.1 u.2.val.property⟩
  obtain ⟨ρ, ha, hu, he⟩ := compress ν _ (hA.union (finite_range pull)) id
  refine ⟨ρ, ha, hu, ?_, fun s hs => he s (Or.inl hs) _ s.property rfl⟩
  intro i s hs
  exact (he _ (Or.inr (mem_range_self (f := pull) (i, ⟨s, hs⟩))) _ (hp i s.property) rfl).trans
    ((Measure.map_apply (hp i) s.property).symm.trans (congrArg (fun m : Measure X => m s.val) (hν i)))

/- 用同一个超滤子取所有集合上的质量极限。 -/
private theorem limits {J : Type} (P : Measure Y → Prop) (Q : J → Measure Y → Prop)
    (h : ∀ (F : Finset (Event X)) (T : Finset J),
      ∃ ν : Measure Y, P ν ∧ Matches p μ F ν ∧ ∀ t ∈ T, Q t ν) :
    ∃ (u : Ultrafilter (Measure Y)) (m : Set Y → ℝ≥0∞),
      (∀ s, Tendsto (fun ν : Measure Y => ν s) (u : Filter (Measure Y)) (𝓝 (m s))) ∧
      (∀ᶠ ν in (u : Filter (Measure Y)), P ν) ∧
      (∀ i (s : Set X), MeasurableSet s → m (p i ⁻¹' s) = μ s) ∧
      ∀ t, ∀ᶠ ν in (u : Filter (Measure Y)), Q t ν := by
  classical
  choose v hv hm hq using h
  let a := Ultrafilter.of (atTop : Filter (Finset (Event X) × Finset J))
  let u := a.map (fun z => v z.1 z.2)
  let m (s : Set Y) := (u.map fun ν => ν s).lim
  have hl (s : Set Y) : Tendsto (fun ν : Measure Y => ν s) (u : Filter (Measure Y))
      (𝓝 (m s)) := by
    rw [Tendsto, ← Ultrafilter.coe_map]
    exact Ultrafilter.le_nhds_lim _
  have ev (R : Measure Y → Prop) (z : Finset (Event X) × Finset J)
      (hz : ∀ w ≥ z, R (v w.1 w.2)) : ∀ᶠ ν in (u : Filter (Measure Y)), R ν := by
    rw [show (u : Filter (Measure Y)) = _ from Ultrafilter.coe_map _ _, eventually_map]
    exact (eventually_atTop.2 ⟨z, hz⟩).filter_mono (Ultrafilter.of_le _)
  refine ⟨u, m, hl, ev _ (∅, ∅) (fun w _ => hv _ _), ?_, ?_⟩
  · intro i s hs
    apply tendsto_nhds_unique (hl _)
    apply tendsto_const_nhds.congr'
    exact ev _ ({⟨s, hs⟩}, ∅) fun w hw =>
      (hm _ _ i ⟨s, hs⟩ (hw.1 (Finset.mem_singleton_self _))).symm
  · intro t
    exact ev _ (∅, {t}) fun w hw => hq _ _ t (hw.2 (Finset.mem_singleton_self _))

private theorem cover_iff [Finite I] (hp : ∀ i, Measurable (p i)) :
    (∃ ν : Measure Y, ∀ i, ν.map (p i) = μ) ↔ CoverTests p μ := by
  classical
  constructor
  · rintro ⟨ν, hν⟩
    have hb (t : Test Y) : ∃ B : Finset ℕ,
        ν (⋃ n, (t.1 n).val) ≤ t.2 ∨ t.2 ≤ ∑ n ∈ B, ν (t.1 n).val := by
      rcases le_or_gt (ν (⋃ n, (t.1 n).val)) t.2 with h | h
      · exact ⟨∅, Or.inl h⟩
      have h' := h.trans_le (measure_iUnion_le (μ := ν) (fun n => (t.1 n).val))
      rw [ENNReal.tsum_eq_iSup_sum, lt_iSup_iff] at h'
      obtain ⟨B, hB⟩ := h'
      exact ⟨B, Or.inr hB.le⟩
    choose b hb using hb
    refine ⟨b, ?_⟩
    intro F T
    let U (t : Test Y) : Event Y :=
      ⟨⋃ n, (t.1 n).val, MeasurableSet.iUnion fun n => (t.1 n).property⟩
    let S (t : Test Y) := insert (U t) (t.1 '' (b t : Set ℕ))
    have hS (t : Test Y) : (S t).Finite := ((b t).finite_toSet.image _).insert _
    obtain ⟨ρ, ha, _, hm, he⟩ := sample hp hν F _
      (T.finite_toSet.biUnion (fun t _ => hS t))
    refine ⟨ρ, ha, hm, ?_⟩
    intro t ht
    have he' (s : Event Y) (hs : s ∈ S t) : ρ s.val = ν s.val :=
      he s (mem_biUnion ht hs)
    rcases hb t with h | h
    · exact Or.inl ((he' (U t) (mem_insert _ _)).trans_le h)
    · right
      refine h.trans_eq (Finset.sum_congr rfl ?_)
      exact fun n hn => (he' (t.1 n) (Or.inr ⟨n, hn, rfl⟩)).symm
  · rintro ⟨b, hb⟩
    obtain ⟨u, m, hl, _, hm, hq⟩ := limits (p := p) (μ := μ) Atomic
      (fun t ν => ν (⋃ n, (t.1 n).val) ≤ t.2 ∨ t.2 ≤ ∑ n ∈ b t, ν (t.1 n).val) hb
    have h0 : m ∅ = 0 := tendsto_nhds_unique (hl ∅) (by simp)
    have add (f : ℕ → Set Y) (hf : ∀ n, MeasurableSet (f n))
        (hd : Pairwise (Function.onFun Disjoint f)) :
        m (⋃ n, f n) = ∑' n, m (f n) := by
      have hsum (B : Finset ℕ) :
          Tendsto (fun ν : Measure Y => ∑ n ∈ B, ν (f n)) (u : Filter (Measure Y))
            (𝓝 (∑ n ∈ B, m (f n))) :=
        tendsto_finsetSum (f := fun n (ν : Measure Y) => ν (f n)) B (fun n _ => hl _)
      rw [ENNReal.tsum_eq_iSup_sum]
      apply le_antisymm
      · apply le_of_forall_lt
        intro r₀ hr₀
        obtain ⟨r, hr₁, hr⟩ := exists_between hr₀
        apply hr₁.trans_le
        let t : Test Y := (fun n => ⟨f n, hf n⟩, r)
        refine le_iSup_of_le (b t) (ge_of_tendsto (hsum (b t)) ?_)
        filter_upwards [hq t, (hl _).eventually_const_lt hr] with ν hν hlt
        exact hν.resolve_left (not_le.mpr hlt)
      · apply iSup_le
        intro B
        apply le_of_tendsto_of_tendsto (hsum B) (hl _)
        exact Eventually.of_forall fun ν => by
          dsimp only
          rw [measure_iUnion hd hf, ENNReal.tsum_eq_iSup_sum]
          exact le_iSup (fun D : Finset ℕ => ∑ n ∈ D, ν (f n)) B
    let ν := Measure.ofMeasurable (fun s _ => m s) h0 (fun {f} => add f)
    refine ⟨ν, fun i => ?_⟩
    ext s hs
    rw [Measure.map_apply (hp i) hs]
    exact (Measure.ofMeasurable_apply _ (hp i hs) (m := fun s _ => m s)
      (m0 := h0) (mU := fun {f} => add f)).trans (hm i s hs)

section Regular

variable [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    [BorelSpace X] [BorelSpace Y] [LocallyCompactSpace Y]

/- 极限在紧集上给出 content。取其正则化后，开集上的质量只会减小。
紧集下界保证总质量仍然是 1。 -/
private theorem regularize (u : Ultrafilter (Measure Y)) (m : Set Y → ℝ≥0∞)
    (hl : ∀ s, Tendsto (fun ν : Measure Y => ν s) (u : Filter (Measure Y)) (𝓝 (m s)))
    (hu : ∀ᶠ ν in (u : Filter (Measure Y)), IsProbabilityMeasure ν)
    (ht : ∀ r : Level, ∃ K, IsCompact K ∧ r.val ≤ m K) :
    ∃ ν : Measure Y, IsProbabilityMeasure ν ∧ ν.InnerRegular ∧
      ∀ U, IsOpen U → ν U ≤ m U := by
  have mono : Monotone m := by
    intro s t h
    exact le_of_tendsto_of_tendsto' (hl s) (hl t) fun _ => measure_mono h
  have hm : m univ = 1 := by
    apply tendsto_nhds_unique (hl _)
    apply tendsto_const_nhds.congr'
    filter_upwards [hu] with ν hν
    exact (measure_univ (μ := ν)).symm
  have fin (s : Set Y) : m s ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((mono (subset_univ s)).trans_eq hm)
  let C : Content Y := {
    toFun := fun K => (m K).toNNReal
    mono' := fun K L h => ENNReal.toNNReal_mono (fin _) (mono h)
    sup_disjoint' := by
      intro K L hd _ hL
      change (m ((K : Set Y) ∪ L)).toNNReal = _
      have e : m ((K : Set Y) ∪ L) = m K + m L := by
        apply tendsto_nhds_unique (hl _)
        apply ((hl K).add (hl L)).congr'
        exact Eventually.of_forall fun _ => (measure_union hd hL.measurableSet).symm
      rw [e, ENNReal.toNNReal_add (fin _) (fin _)]
    sup_le' := by
      intro K L
      rw [← ENNReal.toNNReal_add (fin _) (fin _)]
      exact ENNReal.toNNReal_mono (ENNReal.add_ne_top.mpr ⟨fin _, fin _⟩)
        (le_of_tendsto_of_tendsto' (hl ((K : Set Y) ∪ L)) ((hl K).add (hl L))
          (fun _ => measure_union_le _ _)) }
  have hC (K : Compacts Y) : C K = m K := ENNReal.coe_toNNReal (fin _)
  have hop (U : Set Y) (ho : IsOpen U) : C.measure U ≤ m U := by
    rw [C.measure_apply ho.measurableSet, C.outerMeasure_of_isOpen U ho]
    exact iSup₂_le fun K hK => (hC K).trans_le (mono hK)
  have prob : IsProbabilityMeasure C.measure := by
    constructor
    apply le_antisymm ((hop univ isOpen_univ).trans_eq hm)
    apply le_of_forall_lt
    intro r hr
    obtain ⟨s, hrs, hs⟩ := exists_between hr
    obtain ⟨K, hK, hk⟩ := ht ⟨s, hs⟩
    rw [C.measure_apply MeasurableSet.univ, C.outerMeasure_of_isOpen univ isOpen_univ]
    exact hrs.trans_le (hk.trans ((hC ⟨K, hK⟩).symm.trans_le
      (C.le_innerContent _ _ (subset_univ _))))
  exact ⟨C.measure, prob, inferInstance, hop⟩

private theorem tight_iff [Finite I] (hp : ∀ i, Continuous (p i))
    [IsProbabilityMeasure μ] [μ.InnerRegular] :
    (∃ ν : Measure Y, IsProbabilityMeasure ν ∧ ν.InnerRegular ∧ ∀ i, ν.map (p i) = μ) ↔
      TightTests p μ := by
  classical
  constructor
  · rintro ⟨ν, hν, hr, he⟩
    have h (r : Level) : ∃ K, IsCompact K ∧ r.val ≤ ν K := by
      obtain ⟨K, _, hc, hk⟩ := MeasurableSet.univ.exists_lt_isCompact (μ := ν)
        (r.property.trans_eq measure_univ.symm)
      exact ⟨K, hc, hk.le⟩
    choose K hc hk using h
    refine ⟨K, hc, ?_⟩
    intro F T
    let A (r : Level) : Event Y := ⟨K r, (hc r).measurableSet⟩
    obtain ⟨ρ, ha, hu, hm, hs⟩ := sample (fun i => (hp i).measurable) he F _
      (T.finite_toSet.image A)
    exact ⟨ρ, ha, ⟨hu.trans measure_univ⟩, hm, fun r hrt =>
      (hk r).trans_eq (hs (A r) (mem_image_of_mem A hrt)).symm⟩
  · rintro ⟨K, hc, h⟩
    obtain ⟨u, m, hl, hu, hm, hq⟩ := limits (p := p) (μ := μ) IsProbabilityMeasure
      (fun r ν => r.val ≤ ν (K r)) (by
        intro F T
        obtain ⟨ν, _, hpν, hmν, htν⟩ := h F T
        exact ⟨ν, hpν, hmν, htν⟩)
    obtain ⟨ν, hν, hr, hop⟩ := regularize u m hl hu
      (fun r => ⟨K r, hc r, ge_of_tendsto (hl _) (hq r)⟩)
    refine ⟨ν, hν, hr, fun i => ?_⟩
    have hi := (hp i).measurable
    have : IsProbabilityMeasure (ν.map (p i)) := Measure.isProbabilityMeasure_map hi.aemeasurable
    apply Measure.eq_of_le_of_isProbabilityMeasure
    apply Measure.le_iff.mpr
    intro s hs
    rw [s.measure_eq_iInf_isOpen μ]
    refine le_iInf fun U => le_iInf fun hU => le_iInf fun ho => ?_
    apply (measure_mono hU).trans
    rw [Measure.map_apply hi ho.measurableSet]
    exact (hop _ (ho.preimage (hp i))).trans_eq (hm i U ho.measurableSet)

/- 这里只在有限个代表点上使用共同原像，故不需要选择函数可测。 -/
private theorem universal [Finite I] [Nonempty I] (hp : ∀ i, Continuous (p i))
    (hc : ∀ K : Set X, IsCompact K → IsCompact (⋂ i, p i ⁻¹' K)) :
    (∀ μ : Measure X, IsProbabilityMeasure μ → μ.InnerRegular →
      ∃ ν : Measure Y, IsProbabilityMeasure ν ∧ ν.InnerRegular ∧ ∀ i, ν.map (p i) = μ) ↔
      ∀ x : X, ∃ y : Y, ∀ i, p i y = x := by
  classical
  constructor
  · intro h x
    have hr : (Measure.dirac x).InnerRegular := by
      constructor
      intro A hA r hrs
      have hx : x ∈ A := by
        by_contra hx
        simp [Measure.dirac_apply, hx] at hrs
      exact ⟨{x}, singleton_subset_iff.mpr hx, isCompact_singleton, by simpa [hx] using hrs⟩
    obtain ⟨ν, hν, _, he⟩ := h (Measure.dirac x) inferInstance hr
    have hall : ∀ᵐ y ∂ν, ∀ i, p i y = x := by
      apply ae_all_iff.mpr
      intro i
      apply ae_of_ae_map (p := fun z => z = x) (hp i).measurable.aemeasurable
      rw [he i]
      simp
    exact hall.exists
  · intro hf μ hμ hr
    choose j hj using hf
    apply (tight_iff hp).mpr
    have h (r : Level) : ∃ K, IsCompact K ∧ r.val ≤ μ K := by
      obtain ⟨K, _, hK, hm⟩ := MeasurableSet.univ.exists_lt_isCompact (μ := μ)
        (r.property.trans_eq measure_univ.symm)
      exact ⟨K, hK, hm.le⟩
    choose K hk hm using h
    let B (r : Level) := ⋂ i, p i ⁻¹' K r
    have hb (r : Level) : IsCompact (B r) := hc _ (hk r)
    refine ⟨B, hb, ?_⟩
    intro F T
    let E (r : Level) : Event X := ⟨K r, (hk r).measurableSet⟩
    obtain ⟨ν, ha, hu, he⟩ := compress μ _ (F.finite_toSet.union (T.finite_toSet.image E)) j
    refine ⟨ν, ha, ⟨hu.trans measure_univ⟩, ?_, ?_⟩
    · intro i s hs
      apply he s (Or.inl hs) _ ((hp i).measurable s.property)
      ext x
      simp [hj]
    · intro r hrT
      apply (hm r).trans_eq
      symm
      apply he (E r) (Or.inr (mem_image_of_mem E hrT)) _ (hb r).measurableSet
      ext x
      simp [B, hj, E]

end Regular

section Group

variable {G : Type} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [T2Space G] [IsTopologicalGroup G]

omit [LocallyCompactSpace G] [T2Space G] in
private theorem continuous_four (i : Bool × Bool) : Continuous (fourMaps G i) := by
  rcases i with ⟨a, b⟩
  unfold fourMaps
  cases a <;> cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop

/- 前两个投影同时落在 C 内，就把整个三元组限制在紧盒内。 -/
omit [LocallyCompactSpace G] [IsTopologicalGroup G] in
private theorem boxes [MeasurableSpace (G × G)] [BorelSpace (G × G)]
    [MeasurableSpace (G × G × G)] [BorelSpace (G × G × G)]
    {μ : Measure (G × G)} [IsProbabilityMeasure μ] [μ.InnerRegular]
    (h : ∀ F : Finset (Event (G × G)), ∃ ν : Measure (G × G × G),
      Atomic ν ∧ IsProbabilityMeasure ν ∧ Matches (fourMaps G) μ F ν) :
    TightTests (fourMaps G) μ := by
  classical
  have hc (r : Level) : ∃ C : Set (G × G), IsCompact C ∧ μ Cᶜ ≤ (1 - r.val) / 2 := by
    have hp := ENNReal.half_pos (tsub_pos_of_lt r.property).ne'
    obtain ⟨C, _, hC, he⟩ := MeasurableSet.univ.exists_isCompact_sdiff_lt
      (measure_ne_top μ univ) hp.ne'
    exact ⟨C, hC, by simpa only [Set.sdiff_eq, univ_inter] using he.le⟩
  choose C hc hsmall using hc
  let K (r : Level) := (Prod.fst '' C r) ×ˢ ((Prod.snd '' C r) ×ˢ (Prod.fst '' C r))
  have hk (r : Level) : IsCompact (K r) :=
    ((hc r).image continuous_fst).prod
      (((hc r).image continuous_snd).prod ((hc r).image continuous_fst))
  refine ⟨K, hk, ?_⟩
  intro F T
  let E (r : Level) : Event (G × G) := ⟨(C r)ᶜ, (hc r).measurableSet.compl⟩
  obtain ⟨ν, ha, hν, hm⟩ := h (F ∪ T.image E)
  refine ⟨ν, ha, hν, fun i s hs => hm i s (Finset.mem_union_left _ hs), ?_⟩
  intro r hr
  have hs (i : Bool × Bool) : ν (fourMaps G i ⁻¹' (C r)ᶜ) ≤ (1 - r.val) / 2 :=
    (hm i (E r) (Finset.mem_union_right _ (Finset.mem_image_of_mem E hr))).trans_le (hsmall r)
  have hsub : (K r)ᶜ ⊆ (fourMaps G (false, false) ⁻¹' (C r)ᶜ) ∪
      (fourMaps G (true, false) ⁻¹' (C r)ᶜ) := by
    rintro ⟨x, y, z⟩ ht
    change (x, y) ∉ C r ∨ (z, y) ∉ C r
    by_contra! hxy
    exact ht ⟨⟨(x, y), hxy.1, rfl⟩, ⟨(x, y), hxy.1, rfl⟩, ⟨(z, y), hxy.2, rfl⟩⟩
  have hle : ν (K r)ᶜ ≤ 1 - r.val :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans
      ((add_le_add (hs _) (hs _)).trans_eq (ENNReal.add_halves _)))
  calc
    r.val = 1 - (1 - r.val) := (ENNReal.sub_sub_cancel ENNReal.one_ne_top r.property.le).symm
    _ ≤ 1 - ν (K r)ᶜ := tsub_le_tsub_left hle 1
    _ = ν (K r) := by rw [← prob_compl_eq_one_sub (hk r).measurableSet.compl, compl_compl]

private theorem group_criterion : GroupCriterion G := by
  classical
  unfold GroupCriterion
  let : MeasurableSpace (G × G) := borel _
  let : MeasurableSpace (G × G × G) := borel _
  have : BorelSpace (G × G) := ⟨rfl⟩
  have : BorelSpace (G × G × G) := ⟨rfl⟩
  intro μ hμ hr
  have forward (h : ∃ ν : Measure (G × G × G), IsProbabilityMeasure ν ∧
      ∀ i, ν.map (fourMaps G i) = μ) (F : Finset (Event (G × G))) :
      ∃ ν : Measure (G × G × G), Atomic ν ∧ IsProbabilityMeasure ν ∧
        Matches (fourMaps G) μ F ν := by
    obtain ⟨ν, hν, he⟩ := h
    obtain ⟨ρ, ha, hu, hm, _⟩ := sample (fun i => (continuous_four i).measurable) he F ∅
      finite_empty
    exact ⟨ρ, ha, ⟨hu.trans measure_univ⟩, hm⟩
  have rev := (tight_iff (μ := μ) (p := fourMaps G) continuous_four).mpr
  refine ⟨⟨forward, ?_⟩, fun h => rev (boxes (forward h))⟩
  intro h
  obtain ⟨ν, hν, _, he⟩ := rev (boxes h)
  exact ⟨ν, hν, he⟩

end Group

end CommonLift

theorem OMA.solution : type_of% @OMA.S_mo_149634_c2.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro I X Y _ _ _ _ _ _ _ _ _ p hp μ
    exact CommonLift.cover_iff (fun i => (hp i).continuous.measurable)
  · intro I X Y _ _ _ _ _ _ _ _ _ _ _ p hp μ hμ hr
    exact CommonLift.tight_iff (fun i => (hp i).continuous)
  · intro I X Y _ _ _ _ _ _ _ _ _ _ _ _ p hp hc
    exact CommonLift.universal (fun i => (hp i).continuous) hc
  · intro G _ _ _ _ _
    exact CommonLift.group_criterion
