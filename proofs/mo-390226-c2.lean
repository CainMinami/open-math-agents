import OMAStatements.S_mo_390226_c2

namespace OMA.S_mo_390226_c2
open Filter Set Topology

variable {A : Set ℝ} {s : ℝ}

private theorem necessary (h : LimitLaw A s) :
    EdgeControl (empirical A s) s ∧
    ∀ x ∈ Ioo 0 s, ∃ r : ℝ, (x ∈ A → r = 0) ∧ BinTest (empirical A s) x r := by
  obtain ⟨F, d, hc, _, _, _, ht, hd, hf⟩ := h
  constructor
  · intro x _ ε he
    filter_upwards [Metric.tendsto_nhds.mp (hc.tendsto x) ε he] with y hy
    exact ((ht y).dist (ht x)).eventually (gt_mem_nhds hy)
  intro x hx
  refine ⟨d x, (hf x hx).2.2, ?_⟩
  intro ε he
  have hdx := hd.continuousAt (isOpen_Ioo.mem_nhds hx)
  filter_upwards [isOpen_Ioo.mem_nhds hx,
    Metric.tendsto_nhds.mp hdx ε he] with u hu hux
  have hs := hasDerivAt_iff_tendsto_slope.mp (hf u hu).1
  filter_upwards [(hs.dist (tendsto_const_nhds (x := d x))).eventually
    (gt_mem_nhds hux)] with v hv
  rw [slope_def_field] at hv
  exact ((((ht v).sub (ht u)).div_const (v - u)).dist
    (tendsto_const_nhds (x := d x))).eventually (gt_mem_nhds hv)

private theorem basic (h : Samplable A) (hs : 0 < s) :
    ∀ᶠ t in atTop, Monotone (empirical A s t) ∧
      (∀ x ≤ 0, empirical A s t x = 0) ∧ (∀ x ≥ s, empirical A s t x = 1) := by
  filter_upwards [h s hs] with t ht
  have sub : ∀ {u v : ℝ}, u ≤ v → pairs A u t ⊆ pairs A v t := by
    rintro u v huv p ⟨a,b,c,d,e⟩
    exact ⟨a,b,c,d,e.trans_le huv⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    unfold empirical
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast ncard_le_ncard (sub (min_le_min_right s hxy))
      (ht.1.subset (sub (min_le_right y s)))
  · intro x hx
    have hem : pairs A (min x s) t = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro p ⟨_,_,hp,_,hd⟩
      exact (not_lt_of_ge (sub_pos.mpr hp).le) (hd.trans_le ((min_le_left _ _).trans hx))
    simp [empirical, hem]
  · intro x hx
    have hp : 0 < (pairs A s t).ncard := (ncard_pos ht.1).mpr ht.2
    rw [empirical, min_eq_right hx, div_self (by positivity)]

private def Profile (F d : ℝ → ℝ) (s : ℝ) : Prop :=
  Continuous F ∧ Monotone F ∧ (∀ x ≤ 0, F x = 0) ∧ (∀ x ≥ s, F x = 1) ∧
    ∀ x ∈ Ioo 0 s, HasDerivAt F (d x) x

private theorem unique {F G d : ℝ → ℝ} (hf : Profile F d s) (hg : Profile G d s) :
    F = G := by
  funext x
  rcases le_or_gt x 0 with hx | hx
  · rw [hf.2.2.1 x hx, hg.2.2.1 x hx]
  rcases le_or_gt s x with hy | hy
  · rw [hf.2.2.2.1 x hy, hg.2.2.2.1 x hy]
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun y => F y - G y) (fun _ => 0)
    hx (hf.1.sub hg.1).continuousOn (by
      intro y h
      have hm : y ∈ Ioo 0 s := ⟨h.1, h.2.trans hy⟩
      simpa using (hf.2.2.2.2 y hm).fun_sub (hg.2.2.2.2 y hm))
  rw [hf.2.2.1 0 le_rfl, hg.2.2.1 0 le_rfl, sub_zero, sub_zero, sub_zero] at hc
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp hc.symm).resolve_right hx.ne')

private theorem extractProfile (h : Samplable A) (hs : 0 < s)
    (he : EdgeControl (empirical A s) s) {d : ℝ → ℝ}
    (hb : ∀ x ∈ Ioo 0 s, BinTest (empirical A s) x (d x))
    (U : Ultrafilter ℝ) (hu : (U : Filter ℝ) ≤ atTop) :
    ∃ F, Profile F d s ∧ ContinuousOn d (Ioo 0 s) ∧
      ∀ x, Tendsto (fun t => empirical A s t x) U (𝓝 (F x)) := by
  have hbsc := (basic h hs).filter_mono hu
  have bounded (x : ℝ) : ∀ᶠ t in (U : Filter ℝ), empirical A s t x ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [hbsc] with t ht
    constructor
    · rcases le_total x 0 with hx | hx
      · exact (ht.2.1 x hx).ge
      · exact (ht.2.1 0 le_rfl).ge.trans (ht.1 hx)
    · rcases le_total s x with hx | hx
      · exact (ht.2.2 x hx).le
      · exact (ht.1 hx).trans (ht.2.2 s le_rfl).le
  have lim (x : ℝ) : ∃ z, Tendsto (fun t => empirical A s t x) U (𝓝 z) := by
    obtain ⟨z, _, hz⟩ := isCompact_Icc.ultrafilter_le_nhds
      (Ultrafilter.map (fun t => empirical A s t x) U) (by
        rw [Ultrafilter.coe_map, le_principal_iff]
        exact bounded x)
    rw [Ultrafilter.coe_map] at hz
    exact ⟨z, hz⟩
  choose F ht using lim
  have left (x : ℝ) (hx : x ≤ 0) : F x = 0 :=
    tendsto_nhds_unique (ht x) (tendsto_const_nhds.congr'
      (hbsc.mono fun _ h' => (h'.2.1 x hx).symm))
  have right (x : ℝ) (hx : s ≤ x) : F x = 1 :=
    tendsto_nhds_unique (ht x) (tendsto_const_nhds.congr'
      (hbsc.mono fun _ h' => (h'.2.2 x hx).symm))
  have edge (x : ℝ) (hx : x ∈ ({0,s} : Set ℝ)) : ContinuousAt F x := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [he x hx _ (half_pos hε)] with y hy
    exact lt_of_le_of_lt (le_of_tendsto ((ht y).dist (ht x))
      ((hy.filter_mono hu).mono fun _ h' => h'.le)) (half_lt_self hε)
  have localBound (x : ℝ) (hx : x ∈ Ioo 0 s) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ u in 𝓝 x, ∀ᶠ v in 𝓝[≠] u, dist (slope F u v) (d x) ≤ ε := by
    filter_upwards [hb x hx ε hε] with u hu'
    filter_upwards [hu'] with v hv
    rw [slope_def_field]
    exact le_of_tendsto ((((ht v).sub (ht u)).div_const (v - u)).dist
      tendsto_const_nhds) ((hv.filter_mono hu).mono fun _ h' => h'.le)
  have der (x : ℝ) (hx : x ∈ Ioo 0 s) : HasDerivAt F (d x) x := by
    apply hasDerivAt_iff_tendsto_slope.mpr
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    exact (localBound x hx _ (half_pos hε)).self_of_nhds.mono
      fun _ h' => h'.trans_lt (half_lt_self hε)
  refine ⟨F, ⟨continuous_iff_continuousAt.mpr ?_, ?_, left, right, der⟩, ?_, ht⟩
  · intro x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [ContinuousAt, left x hx.le]
      apply tendsto_const_nhds.congr'
      filter_upwards [gt_mem_nhds hx] with y hy'
      exact (left y (le_of_lt hy')).symm
    · exact edge 0 (by simp)
    rcases lt_trichotomy x s with hy | rfl | hy
    · exact (der x ⟨hx,hy⟩).continuousAt
    · exact edge _ (by simp)
    · rw [ContinuousAt, right x hy.le]
      apply tendsto_const_nhds.congr'
      filter_upwards [lt_mem_nhds hy] with y hy'
      exact (right y (le_of_lt hy')).symm
  · intro x y hxy
    exact le_of_tendsto_of_tendsto (ht x) (ht y) (hbsc.mono fun _ h' => h'.1 hxy)
  · intro x hx
    apply ContinuousAt.continuousWithinAt
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [isOpen_Ioo.mem_nhds hx, localBound x hx _ (half_pos hε)] with u hu' hb'
    have ht' := hasDerivAt_iff_tendsto_slope.mp (der u hu')
    exact (le_of_tendsto (ht'.dist tendsto_const_nhds) hb').trans_lt (half_lt_self hε)

end OMA.S_mo_390226_c2

open OMA.S_mo_390226_c2 Filter Set Topology

theorem OMA.solution : type_of% @OMA.S_mo_390226_c2.main := by
  intro A _ _
  constructor
  · rintro ⟨h, hl⟩
    exact ⟨h, fun s hs => necessary (hl s hs)⟩
  rintro ⟨h, hc⟩
  refine ⟨h, ?_⟩
  intro s hs
  obtain ⟨he, hb⟩ := hc s hs
  choose! d hd using hb
  have extU := extractProfile h hs he (d := d) (fun x hx => (hd x hx).2)
  obtain ⟨F, hf, hcd, _⟩ := extU _ (Ultrafilter.of_le atTop)
  refine ⟨F, d, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, ?_, hcd, ?_⟩
  · intro x
    apply (tendsto_iff_ultrafilter _ _ _).mpr
    intro U hu
    obtain ⟨G, hg, _, ht⟩ := extU U hu
    rw [OMA.S_mo_390226_c2.unique hf hg]
    exact ht x
  · intro x hx
    have hdx := hf.2.2.2.2 x hx
    exact ⟨hdx, hdx.nonneg_of_monotone hf.2.1, (hd x hx).1⟩
