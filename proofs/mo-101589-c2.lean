import OMAStatements.S_mo_101589_c2
/- Geometric and integration lemmas through clipped_representative adapted from
   proofs/mo-101589.lean in lefttosolve2/open-math-agents. -/
open OMA.S_mo_101589_c2
open Set Filter Metric Topology MeasureTheory
open TopologicalSpace

lemma bin_binary (S : Set Plane) (hS : Convex ℝ S) : IsConvexBinary (bin S) := by
  classical
  constructor
  · intro x
    by_cases h : x ∈ S <;> simp [bin, h]
  · have hh : Function.support (bin S) = S := by
      ext x
      by_cases h : x ∈ S <;> simp [bin, h, Function.mem_support]
    rwa [hh]

lemma near_convex {A : ℕ → Set Plane} {K : Set Plane}
    (hA : ∀ n, Convex ℝ (A n)) (hc : IsClosed K)
    (hnear : ∀ ε > 0, ∀ᶠ n in atTop,
      (∀ x ∈ K, ∃ y ∈ A n, dist x y < ε) ∧
      (∀ y ∈ A n, ∃ x ∈ K, dist y x < ε)) :
    Convex ℝ K := by
  intro x hx y hy a b ha hb hab
  rw [← hc.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := (hnear (ε / 2) (by positivity)).exists
  obtain ⟨u, hu, hxu⟩ := hn.1 x hx
  obtain ⟨v, hv, hyv⟩ := hn.1 y hy
  obtain ⟨z, hz, hzdist⟩ := hn.2 _ (hA n hu hv ha hb hab)
  refine ⟨z, hz, lt_of_le_of_lt (dist_triangle _ (a • u + b • v) _) ?_⟩
  have hh := dist_add_add_le (a • x) (b • y) (a • u) (b • v)
  rw [dist_smul₀, dist_smul₀, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at hh
  have ha' := mul_le_mul_of_nonneg_left hxu.le ha
  have hb' := mul_le_mul_of_nonneg_left hyv.le hb
  have hs : a * (ε / 2) + b * (ε / 2) = ε / 2 := by rw [← add_mul, hab, one_mul]
  linarith

lemma dual_decrease (L : Plane →L[ℝ] ℝ) (hL : L ≠ 0) {r : ℝ} (hr : 0 < r) :
    ∃ w : Plane, ‖w‖ < r ∧ L w < -(r / 4 * ‖L‖) := by
  have hnorm : 0 < ‖L‖ := norm_pos_iff.mpr hL
  have h : ∃ v : Plane, ‖L v‖ > (‖L‖ / 2) * ‖v‖ := by
    by_contra! hh
    have := L.opNorm_le_bound (show 0 ≤ ‖L‖ / 2 by positivity) hh
    linarith
  obtain ⟨v, hv⟩ := h
  have hv0 : v ≠ 0 := by
    intro he
    simp [he] at hv
  have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hr' : 0 < r / (2 * ‖v‖) := by positivity
  obtain ⟨u, hu, huw⟩ : ∃ u : Plane, ‖u‖ = ‖v‖ ∧ L u = -‖L v‖ := by
    rcases le_or_gt (L v) 0 with h | h
    · exact ⟨v, rfl, by rw [Real.norm_eq_abs, abs_of_nonpos h, neg_neg]⟩
    · exact ⟨-v, norm_neg _, by rw [map_neg, Real.norm_of_nonneg h.le]⟩
  refine ⟨(r / (2 * ‖v‖)) • u, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg hr'.le, hu]
    calc
      r / (2 * ‖v‖) * ‖v‖ = r / 2 := by field_simp
      _ < r := by linarith
  · rw [map_smul, huw, smul_eq_mul]
    calc
      r / (2 * ‖v‖) * -‖L v‖ < r / (2 * ‖v‖) * -((‖L‖ / 2) * ‖v‖) :=
        mul_lt_mul_of_pos_left (neg_lt_neg hv) hr'
      _ = -(r / 4 * ‖L‖) := by field_simp; ring

lemma near_indicator {A : ℕ → Set Plane} {K : Set Plane}
    (hA : ∀ n, Convex ℝ (A n)) (hAc : ∀ n, IsClosed (A n))
    (hK : IsClosed K)
    (hnear : ∀ ε > 0, ∀ᶠ n in atTop,
      (∀ x ∈ K, ∃ y ∈ A n, dist x y < ε) ∧
      (∀ y ∈ A n, ∃ x ∈ K, dist y x < ε))
    {x : Plane} (hx : x ∉ frontier K) :
    ∀ᶠ n in atTop, bin (A n) x = bin K x := by
  classical
  by_cases hk : x ∈ K
  · have hi : x ∈ interior K := by
      by_contra h
      exact hx ⟨subset_closure hk, h⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hi
    filter_upwards [hnear (r / 4) (by positivity)] with n hn
    have ha : x ∈ A n := by
      by_contra h
      obtain ⟨L, t, ht, hsep⟩ := geometric_hahn_banach_point_closed (hA n) (hAc n) h
      have hL : L ≠ 0 := by
        intro he
        obtain ⟨y, hy, _⟩ := hn.1 x hk
        have hh := hsep y hy
        simp [he] at ht hh
        linarith
      obtain ⟨w, hw, hLw⟩ := dual_decrease L hL hr
      have hxw : x + w ∈ K := interior_subset (hball (by
        rw [mem_ball, dist_eq_norm]
        simpa using hw))
      obtain ⟨y, hy, hd⟩ := hn.1 (x + w) hxw
      have hnL : 0 < ‖L‖ := norm_pos_iff.mpr hL
      have hbound := L.le_opNorm (y - (x + w))
      have hmul := mul_lt_mul_of_pos_left (show ‖y - (x + w)‖ < r / 4 by
        rwa [← dist_eq_norm, dist_comm]) hnL
      rw [map_sub, map_add, Real.norm_eq_abs] at hbound
      have habs := le_abs_self (L y - (L x + L w))
      have hh := hsep y hy
      linarith [show ‖L‖ * (r / 4) = r / 4 * ‖L‖ by ring]
    simp [bin, ha, hk]
  · obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hK.isOpen_compl x hk
    filter_upwards [hnear r hr] with n hn
    have ha : x ∉ A n := by
      intro h
      obtain ⟨y, hy, hd⟩ := hn.2 x h
      exact (hb (show y ∈ ball x r by rwa [mem_ball, dist_comm])) hy
    simp [bin, ha, hk]

abbrev Domain (r : ℝ) := ↥(closedBall (0 : Plane) r)

def carrier {r : ℝ} (U : NonemptyCompacts (Domain r)) : Set Plane :=
  Subtype.val '' (U : Set (Domain r))

lemma carrier_compact {r : ℝ} (U : NonemptyCompacts (Domain r)) :
    IsCompact (carrier U) :=
  U.isCompact.image continuous_subtype_val

lemma carrier_exists {r : ℝ} {S : Set Plane} (hc : IsCompact S)
    (hn : S.Nonempty) (hs : S ⊆ closedBall (0 : Plane) r) :
    ∃ U : NonemptyCompacts (Domain r), carrier U = S := by
  let T : Set (Domain r) := Subtype.val ⁻¹' S
  have ht : IsCompact T :=
    isClosed_closedBall.isClosedEmbedding_subtypeVal.isCompact_preimage hc
  obtain ⟨x, hx⟩ := hn
  have hne : T.Nonempty := ⟨⟨x, hs hx⟩, hx⟩
  refine ⟨⟨⟨T, ht⟩, hne⟩, ?_⟩
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hz
  · intro hy
    exact ⟨⟨y, hs hy⟩, hy, rfl⟩

lemma carrier_near {r : ℝ} {U : ℕ → NonemptyCompacts (Domain r)}
    {V : NonemptyCompacts (Domain r)} (h : Tendsto U atTop (𝓝 V)) :
    ∀ ε > 0, ∀ᶠ n in atTop,
      (∀ x ∈ carrier V, ∃ y ∈ carrier (U n), dist x y < ε) ∧
      (∀ y ∈ carrier (U n), ∃ x ∈ carrier V, dist y x < ε) := by
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h ε hε
  filter_upwards [eventually_ge_atTop N] with n hn
  have hd : hausdorffDist (U n : Set (Domain r)) (V : Set (Domain r)) < ε := by
    rw [← NonemptyCompacts.dist_eq]
    exact hN n hn
  have hfin : hausdorffEDist (U n : Set (Domain r)) (V : Set (Domain r)) ≠ ⊤ := by
    change edist (U n) V ≠ ⊤
    exact edist_ne_top _ _
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := exists_dist_lt_of_hausdorffDist_lt hx
      (by rwa [hausdorffDist_comm]) (by rwa [hausdorffEDist_comm])
    exact ⟨y, ⟨y, hy, rfl⟩, hxy⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := exists_dist_lt_of_hausdorffDist_lt hx hd hfin
    exact ⟨y, ⟨y, hy, rfl⟩, hxy⟩

def disc (R : ℝ) : Set Plane := {q | q.1 ^ 2 + q.2 ^ 2 < R}


lemma disc_subset (R : ℝ) : disc R ⊆ closedBall (0 : Plane) (radius R) := by
  intro q hq
  change q.1 ^ 2 + q.2 ^ 2 < R at hq
  rw [mem_closedBall, Prod.dist_eq, max_le_iff]
  simp only [Prod.fst_zero, Prod.snd_zero, dist_zero_right]
  have hR : R ≤ max R 0 := le_max_left _ _
  constructor
  · rw [Real.norm_eq_abs]
    have h := sq_abs q.1
    unfold radius
    nlinarith [sq_nonneg q.2, sq_nonneg (|q.1| - 1 / 2)]
  · rw [Real.norm_eq_abs]
    have h := sq_abs q.2
    unfold radius
    nlinarith [sq_nonneg q.1, sq_nonneg (|q.2| - 1 / 2)]

lemma disc_measurable (R : ℝ) : MeasurableSet (disc R) :=
  (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).measurableSet

lemma loss_tendsto (R : ℝ) {f : Plane → ℝ} (hf : Integrable f)
    (hb : ∀ q, 0 ≤ f q ∧ f q ≤ 1) {A : ℕ → Set Plane} {K : Set Plane}
    (hA : ∀ n, Convex ℝ (A n)) (hAc : ∀ n, IsClosed (A n))
    (hK : Convex ℝ K) (hKc : IsClosed K)
    (hnear : ∀ ε > 0, ∀ᶠ n in atTop,
      (∀ x ∈ K, ∃ y ∈ A n, dist x y < ε) ∧
      (∀ y ∈ A n, ∃ x ∈ K, dist y x < ε)) :
    Tendsto (fun n => objective R f (bin (A n))) atTop (𝓝 (objective R f (bin K))) := by
  let μ : Measure Plane := volume.restrict (disc R)
  have hfin : volume (disc R) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono (disc_subset R))
      ((isCompact_closedBall _ _).measure_lt_top))
  have hi : Integrable (fun _ : Plane => (1 : ℝ)) μ := integrableOn_const hfin
  change Tendsto (fun n => ∫ q, |f q - bin (A n) q| ∂μ) atTop
    (𝓝 (∫ q, |f q - bin K q| ∂μ))
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
  · intro n
    have hm : AEStronglyMeasurable (bin (A n)) μ :=
      aestronglyMeasurable_const.indicator (hAc n).measurableSet
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using (hf.aestronglyMeasurable.restrict.sub hm).norm
  · exact hi
  · intro n
    filter_upwards with q
    obtain ⟨h0, h1⟩ := hb q
    rcases (bin_binary (A n) (hA n)).1 q with h | h <;>
      rw [h, Real.norm_eq_abs, abs_abs] <;> exact abs_le.mpr (by constructor <;> linarith)
  · have hae : ∀ᵐ q : Plane ∂volume, q ∉ frontier K := by
      rw [ae_iff]
      simpa using hK.addHaar_frontier (volume : Measure Plane)
    filter_upwards [ae_restrict_of_ae hae (s := disc R)] with q hq
    apply tendsto_const_nhds.congr'
    filter_upwards [near_indicator hA hAc hKc hnear hq] with n hn
    rw [hn]

lemma clipped_representative (R : ℝ) (f t : Plane → ℝ) (ht : IsConvexBinary t) :
    ∃ U : NonemptyCompacts (Domain (radius R)),
      Convex ℝ (carrier U) ∧ objective R f (bin (carrier U)) = objective R f t := by
  classical
  let B := closedBall (0 : Plane) (radius R)
  let S := Function.support t ∩ B
  have hs : Convex ℝ S := ht.2.inter (convex_closedBall _ _)
  have heq {q : Plane} (hq : q ∈ disc R) : bin S q = t q := by
    obtain h | h := ht.1 q
    · have hnot : q ∉ S := fun hs' => hs'.1 h
      simp [bin, hnot, h]
    · have hmem : q ∈ S := ⟨by simp [Function.mem_support, h], disc_subset R hq⟩
      simp [bin, hmem, h]
  have hB : IsCompact B := isCompact_closedBall _ _
  by_cases hn : S.Nonempty
  · have hsub : closure S ⊆ B :=
      closure_minimal inter_subset_right isClosed_closedBall
    obtain ⟨U, hU⟩ := carrier_exists
      (hB.of_isClosed_subset isClosed_closure hsub) (hn.mono subset_closure) hsub
    refine ⟨U, hU ▸ hs.closure, ?_⟩
    rw [hU]
    apply integral_congr_ae
    apply (ae_restrict_iff' (disc_measurable R)).2
    have hae : ∀ᵐ q : Plane ∂volume, q ∉ frontier S := by
      rw [ae_iff]
      simpa using hs.addHaar_frontier (volume : Measure Plane)
    filter_upwards [hae] with q hq hqd
    have hmem : q ∈ closure S ↔ q ∈ S := by
      refine ⟨fun h => interior_subset ?_, fun h => subset_closure h⟩
      by_contra h'
      exact hq ⟨h, h'⟩
    have hh := heq hqd
    rw [← hh]
    by_cases h : q ∈ S
    · simp [bin, h, hmem.mpr h]
    · have hnot : q ∉ closure S := fun h' => h (hmem.mp h')
      simp [bin, h, hnot]
  · have hz : (0 : Plane) ∈ B := by
      change dist (0 : Plane) 0 ≤ radius R
      simp [radius, show 0 ≤ max R 0 + 1 by positivity]
    have hsub : ({0} : Set Plane) ⊆ B := singleton_subset_iff.mpr hz
    obtain ⟨U, hU⟩ := carrier_exists isCompact_singleton (singleton_nonempty _) hsub
    refine ⟨U, hU ▸ convex_singleton (0 : Plane), ?_⟩
    rw [hU]
    apply integral_congr_ae
    apply (ae_restrict_iff' (disc_measurable R)).2
    have hae : ∀ᵐ q : Plane ∂volume, q ∉ ({0} : Set Plane) := by
      rw [ae_iff]
      simp
    filter_upwards [hae] with q hq hqd
    rw [← heq hqd]
    simp [bin, hq, show q ∉ S from fun h => hn ⟨q, h⟩]

lemma scan_spec {α : Type} (F : α → ℝ) (b : α) (l : List α) :
    scan F b l ∈ b :: l ∧ ∀ a ∈ b :: l, F (scan F b l) ≤ F a := by
  induction l with
  | nil => simp [scan]
  | cons x xs ih =>
    have hm := ih.1
    simp only [List.mem_cons] at hm
    rw [scan]
    split_ifs with h
    · refine ⟨by simp, ?_⟩
      intro a ha
      simp only [List.mem_cons] at ha
      rcases ha with rfl | rfl | ha
      · exact h.trans (ih.2 _ (by simp))
      · exact le_rfl
      · exact h.trans (ih.2 _ (by simp [ha]))
    · refine ⟨by simp only [List.mem_cons]; tauto, ?_⟩
      intro a ha
      simp only [List.mem_cons] at ha
      rcases ha with rfl | rfl | ha
      · exact ih.2 _ (by simp)
      · exact le_of_not_ge h
      · exact ih.2 _ (by simp [ha])

lemma grids_exist (R : ℝ) : ∃ G, Grids R G := by
  classical
  unfold Grids
  refine Classical.axiomOfChoice (β := fun _ : ℕ => Finset Plane) (r := fun n g =>
    (g : Set Plane) ⊆ closedBall (0 : Plane) (radius R) ∧
    ∀ x ∈ closedBall (0 : Plane) (radius R), ∃ y ∈ g, dist x y < 1 / ((n : ℝ) + 1)) ?_
  intro n
  obtain ⟨s, hs, hf, hc⟩ := (isCompact_closedBall (0 : Plane) (radius R)).finite_cover_balls
    (show 0 < 1 / ((n : ℝ) + 1) by positivity)
  refine ⟨hf.toFinset, by rwa [hf.coe_toFinset], ?_⟩
  intro x hx
  obtain ⟨y, hy, hd⟩ := mem_iUnion₂.mp (hc hx)
  exact ⟨y, hf.mem_toFinset.mpr hy, hd⟩

lemma stage_spec (R : ℝ) (f : Plane → ℝ) {G : ℕ → Finset Plane} (hg : Grids R G) (n : ℕ) :
    (∃ U : NonemptyCompacts (Domain (radius R)), carrier U = stage R f (G n)) ∧
    ∀ S : Finset Plane, S ⊆ G n → S.Nonempty →
      objective R f (bin (stage R f (G n))) ≤ objective R f (bin (polygon S)) := by
  classical
  let l := ((G n).powerset.filter Finset.Nonempty).toList
  let F := fun S => objective R f (bin (polygon S))
  let B := scan F (G n) l
  obtain ⟨hm, hle⟩ := scan_spec F (G n) l
  have hb : B ⊆ G n ∧ B.Nonempty := by
    rcases List.mem_cons.mp hm with h | h
    · change B = G n at h
      rw [h]
      obtain ⟨y, hy, _⟩ := (hg n).2 0 (by simp [radius, show 0 ≤ max R 0 + 1 by positivity])
      exact ⟨Finset.Subset.refl _, y, hy⟩
    · simpa [l, Finset.mem_powerset, B] using h
  constructor
  · obtain ⟨x, hx⟩ := hb.2
    exact carrier_exists (B.finite_toSet.isCompact_convexHull ℝ)
      ⟨x, subset_convexHull ℝ _ hx⟩
      (convexHull_min ((Finset.coe_subset.mpr hb.1).trans (hg n).1) (convex_closedBall _ _))
  · intro S hs hn
    exact hle S (List.mem_cons_of_mem _ (by simp [l, Finset.mem_powerset, hs, hn]))

lemma approximation (R : ℝ) (f : Plane → ℝ) (hf : Integrable f)
    (hb : ∀ q, 0 ≤ f q ∧ f q ≤ 1) {G : ℕ → Finset Plane} (hg : Grids R G)
    (t : Plane → ℝ) (ht : IsConvexBinary t) :
    ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 (objective R f t)) ∧
      ∀ n, objective R f (bin (stage R f (G n))) ≤ u n := by
  classical
  obtain ⟨W, hw, he⟩ := clipped_representative R f t ht
  let δ := fun n : ℕ => 1 / ((n : ℝ) + 1)
  let S := fun n => (G n).filter (fun y => y ∈ thickening (δ n) (carrier W))
  have hcover (n : ℕ) : ∀ x ∈ carrier W, ∃ y ∈ S n, dist x y < δ n := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨y, hy, hd⟩ := (hg n).2 z z.property
    exact ⟨y, Finset.mem_filter.mpr ⟨hy, mem_thickening_iff.mpr
      ⟨z, ⟨z, hz, rfl⟩, by rwa [dist_comm]⟩⟩, hd⟩
  refine ⟨fun n => objective R f (bin (polygon (S n))), ?_, ?_⟩
  · rw [← he]
    apply loss_tendsto R hf hb (fun n => convex_convexHull ℝ (S n : Set Plane))
      (fun n => ((S n).finite_toSet.isCompact_convexHull ℝ).isClosed) hw (carrier_compact W).isClosed
    intro ε hε
    have hd : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [hd.eventually (gt_mem_nhds hε)] with n hn
    constructor
    · intro x hx
      obtain ⟨y, hy, hxy⟩ := hcover n x hx
      exact ⟨y, subset_convexHull ℝ _ hy, hxy.trans hn⟩
    · intro y hy
      have hs : (S n : Set Plane) ⊆ thickening (δ n) (carrier W) :=
        fun _ h => (Finset.mem_filter.mp h).2
      obtain ⟨x, hx, hxy⟩ := mem_thickening_iff.mp (convexHull_min hs (hw.thickening _) hy)
      exact ⟨x, hx, hxy.trans hn⟩
  · intro n
    obtain ⟨z, hz⟩ := W.nonempty
    obtain ⟨y, hy, _⟩ := hcover n z ⟨z, hz, rfl⟩
    exact (stage_spec R f hg n).2 (S n) (Finset.filter_subset _ _) ⟨y, hy⟩

theorem OMA.solution : type_of% @OMA.S_mo_101589_c2.main := by
  classical
  refine ⟨grids_exist, ?_, ?_⟩
  · intro R f hf hb _ G hg A
    let : CompactSpace (Domain (radius R)) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    choose U hU using fun n => (stage_spec R f hg n).1
    have hclosed (n : ℕ) : IsClosed (A n) := by
      rw [show A n = carrier (U n) from (hU n).symm]
      exact (carrier_compact _).isClosed
    have hconv (n : ℕ) : Convex ℝ (A n) := convex_convexHull ℝ _
    constructor
    · have hseq : IsSeqCompact (univ : Set (NonemptyCompacts (Domain (radius R)))) :=
        isCompact_univ.isSeqCompact
      obtain ⟨V, _, φ, hφ, hlim⟩ := hseq.subseq_of_frequently_in
        (x := U) (Frequently.of_forall (fun n => mem_univ (U n)))
      refine ⟨φ, carrier V, hφ, (carrier_compact V).isClosed, ?_⟩
      simpa only [Function.comp_apply, hU, A] using carrier_near hlim
    · intro φ K hφ hK
      have hc := near_convex (A := A ∘ φ) (fun n => hconv (φ n)) hK.1 hK.2
      have hl := loss_tendsto R hf hb (A := A ∘ φ) (fun n => hconv (φ n))
        (fun n => hclosed (φ n)) hc hK.1 hK.2
      have hmin (t) (ht : IsConvexBinary t) : objective R f (bin K) ≤ objective R f t := by
        obtain ⟨u, hu, hle⟩ := approximation R f hf hb hg t ht
        exact le_of_tendsto_of_tendsto hl (hu.comp hφ.tendsto_atTop)
          (Eventually.of_forall (fun n => hle (φ n)))
      refine ⟨bin_binary K hc, ?_, hmin⟩
      obtain ⟨u, hu, hle⟩ := approximation R f hf hb hg _ (bin_binary K hc)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
        (fun n => hmin _ (bin_binary _ (hconv n))) hle
  · intro N p v _ _ T
    let F := fun I : Finset (Fin N) => discreteCost p v (polygon (I.image p))
    let I := scan F ∅ Finset.univ.powerset.toList
    let P := convexHull ℝ (T : Set Plane)
    let J := Finset.univ.filter (fun i => p i ∈ P)
    let Q := convexHull ℝ (J.image p : Set Plane)
    have hsub : Q ⊆ P := by
      apply convexHull_min (s := (J.image p : Set Plane)) _ (convex_convexHull ℝ _)
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (show x ∈ J.image p from hx)
      exact (Finset.mem_filter.mp hi).2
    have hmem (i : Fin N) : p i ∈ Q ↔ p i ∈ P := by
      refine ⟨fun hi => hsub hi, fun hi => subset_convexHull ℝ _ ?_⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
    have hcost : discreteCost p v Q = discreteCost p v P := by
      simp only [discreteCost, hmem]
    have h := (scan_spec F ∅ Finset.univ.powerset.toList).2 J (by simp)
    change F I ≤ discreteCost p v P
    rw [← hcost]
    exact h
