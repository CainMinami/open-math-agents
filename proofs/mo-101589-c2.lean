import OMAStatements.S_mo_101589_c2
/- Geometric and integration lemmas adapted from
   proofs/mo-101589.lean in lefttosolve2/open-math-agents. -/
section
open OMA.S_mo_101589_c2
open Set Filter Metric Topology MeasureTheory TopologicalSpace

lemma bin_binary (S : Set Plane) (hS : Convex ℝ S) : IsConvexBinary (bin S) :=
  ⟨indicator_eq_zero_or_self S _, by simpa [bin, Function.support_const] using hS⟩

lemma near_convex {A : ℕ → Set Plane} {K : Set Plane}
    (hA : ∀ n, Convex ℝ (A n)) (hK : LimitShape A K) : Convex ℝ K := by
  intro x hx y hy a b ha hb hab
  rw [← hK.1.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := (hK.2 _ (half_pos hε)).exists
  have h : K ⊆ thickening (ε / 2) (A n) := fun z hz => mem_thickening_iff.2 (hn.1 z hz)
  obtain ⟨w, hw, hd⟩ := mem_thickening_iff.1 ((hA n).thickening _ (h hx) (h hy) ha hb hab)
  obtain ⟨z, hz, hz'⟩ := hn.2 w hw
  exact ⟨z, hz, (dist_triangle _ w _).trans_lt (by linarith)⟩

lemma near_indicator {A : ℕ → Set Plane} {K : Set Plane}
    (hA : ∀ n, Convex ℝ (A n)) (hAc : ∀ n, IsClosed (A n))
    (hK : LimitShape A K) {x : Plane} (hx : x ∉ frontier K) :
    ∀ᶠ n in atTop, bin (A n) x = bin K x := by
  by_cases hk : x ∈ K
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x
      ((self_sdiff_frontier K).subset ⟨hk, hx⟩)
    filter_upwards [hK.2 (r / 4) (by positivity)] with n hn
    have ha : x ∈ A n := by
      by_contra h
      obtain ⟨L, t, ht, hsep⟩ := geometric_hahn_banach_point_closed (hA n) (hAc n) h
      have key (w : Plane) (hw : ‖w‖ < r) : -(‖L‖ * (r / 4)) < L w := by
        obtain ⟨y, hy, hd⟩ := hn.1 (x + w) (interior_subset (hball (by simpa using hw)))
        rw [dist_comm, dist_eq_norm] at hd
        have := (Real.le_norm_self _).trans (L.le_opNorm_of_le hd.le)
        rw [map_sub, map_add] at this
        linarith [hsep y hy]
      have := L.opNorm_bound_of_ball_bound (half_pos hr) (‖L‖ * (r / 4)) fun w hw => by
        rw [mem_closedBall_zero_iff] at hw
        exact abs_le.2 ⟨(key w (by linarith)).le, by
          linarith [map_neg L w, key (-w) (by rw [norm_neg]; linarith)]⟩
      rw [le_div_iff₀ (half_pos hr)] at this
      linarith [key 0 (by simpa using hr), map_zero L]
    simp [bin, ha, hk]
  · obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hK.1.isOpen_compl x hk
    filter_upwards [hK.2 r hr] with n hn
    have ha : x ∉ A n := fun h => by
      obtain ⟨y, hy, hd⟩ := hn.2 x h
      exact hb (mem_ball'.2 hd) hy
    simp [bin, ha, hk]

lemma disc_subset (R : ℝ) :
    {q : Plane | q.1 ^ 2 + q.2 ^ 2 < R} ⊆ closedBall (0 : Plane) (radius R) := by
  intro q (h : q.1 ^ 2 + q.2 ^ 2 < R)
  rw [mem_closedBall_zero_iff, norm_prod_le_iff]
  have := le_max_left R 0
  have := le_max_right R 0
  unfold radius
  constructor <;> refine abs_le_of_sq_le_sq ?_ (by positivity) <;>
    nlinarith [sq_nonneg q.1, sq_nonneg q.2, sq_nonneg (max R 0)]

lemma loss_tendsto (R : ℝ) {f : Plane → ℝ} (hf : Integrable f)
    (hb : ∀ q, 0 ≤ f q ∧ f q ≤ 1) {A : ℕ → Set Plane} {K : Set Plane}
    (hA : ∀ n, Convex ℝ (A n)) (hAc : ∀ n, IsClosed (A n)) (hK : LimitShape A K) :
    Tendsto (fun n => objective R f (bin (A n))) atTop (𝓝 (objective R f (bin K))) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
  · exact fun n => (hf.aestronglyMeasurable.restrict.sub
      (aestronglyMeasurable_const.indicator (hAc n).measurableSet)).norm
  · exact integrableOn_const (isBounded_closedBall.subset (disc_subset R)).measure_lt_top.ne
  · refine fun n => Eventually.of_forall fun q => ?_
    have := hb q
    by_cases h : q ∈ A n <;> simp [bin, h, abs_le] <;> constructor <;> linarith
  · filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1
      ((near_convex hA hK).addHaar_frontier volume))] with q hq
    exact tendsto_nhds_of_eventually_eq
      ((near_indicator hA hAc hK hq).mono fun n h => by rw [h])

lemma scan_spec {α : Type} (F : α → ℝ) (b : α) (l : List α) :
    scan F b l ∈ b :: l ∧ ∀ a ∈ b :: l, F (scan F b l) ≤ F a := by
  induction l with
  | nil => simp [scan]
  | cons x xs ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at ih ⊢
    rw [scan]
    split_ifs with h
    · exact ⟨by simp, h.trans ih.2.1, le_rfl, fun a ha => h.trans (ih.2.2 a ha)⟩
    · exact ⟨by tauto, ih.2.1, le_of_not_ge h, ih.2.2⟩

lemma stage_spec (R : ℝ) (f : Plane → ℝ) {G : ℕ → Finset Plane} (hg : Grids R G) (n : ℕ) :
    (∃ U : NonemptyCompacts Plane, ↑U = stage R f (G n) ∧
      (U : Set Plane) ⊆ closedBall (0 : Plane) (radius R)) ∧
    ∀ S : Finset Plane, S ⊆ G n → S.Nonempty →
      objective R f (bin (stage R f (G n))) ≤ objective R f (bin (polygon S)) := by
  classical
  let l := ((G n).powerset.filter Finset.Nonempty).toList
  obtain ⟨hm, hle⟩ := scan_spec (fun S => objective R f (bin (polygon S))) (G n) l
  obtain ⟨y, hy, -⟩ := (hg n).2 0 (mem_closedBall_self (by unfold radius; positivity))
  have h : ∀ B ∈ G n :: l, B ⊆ G n ∧ B.Nonempty :=
    List.forall_mem_cons.2 ⟨⟨subset_rfl, y, hy⟩, fun B h => by simpa [l] using h⟩
  have hb := h _ hm
  refine ⟨⟨⟨⟨_, (Finset.finite_toSet _).isCompact_convexHull ℝ⟩, hb.2.to_set.convexHull⟩, rfl,
    convexHull_min ((Finset.coe_subset.mpr hb.1).trans (hg n).1) (convex_closedBall _ _)⟩,
    fun S hs hn => hle S (by simp [l, hs, hn])⟩

lemma approximation (R : ℝ) (f : Plane → ℝ) (hf : Integrable f)
    (hb : ∀ q, 0 ≤ f q ∧ f q ≤ 1) {G : ℕ → Finset Plane} (hg : Grids R G)
    (t : Plane → ℝ) (ht : IsConvexBinary t) :
    ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 (objective R f t)) ∧
      ∀ n, objective R f (bin (stage R f (G n))) ≤ u n := by
  classical
  let W := closure (Function.support t) ∩ closedBall (0 : Plane) (radius R)
  have hWt : ∀ᵐ q ∂volume.restrict {q : Plane | q.1 ^ 2 + q.2 ^ 2 < R}, bin W q = t q := by
    filter_upwards [ae_restrict_mem (measurableSet_lt (by fun_prop) measurable_const),
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 (ht.2.addHaar_frontier volume))]
      with q hq hq'
    have h : q ∈ W ↔ t q ≠ 0 := (and_iff_left (disc_subset R hq)).trans
      (by simp [closure_eq_self_union_frontier, hq'])
    obtain h' | h' := ht.1 q <;> simp [bin, h, h']
  have he : objective R f (bin W) = objective R f t :=
    integral_congr_ae (hWt.mono fun q h => by simp only [h])
  rw [← he]
  rcases W.eq_empty_or_nonempty with h0 | ⟨z, hz⟩
  · refine ⟨fun _ => _, tendsto_const_nhds, fun n => ?_⟩
    obtain ⟨y, hy, -⟩ := (hg n).2 0 (mem_closedBall_self (by unfold radius; positivity))
    refine ((stage_spec R f hg n).2 {y} (by simpa) (Finset.singleton_nonempty _)).trans_eq
      (integral_congr_ae ?_)
    filter_upwards [ae_restrict_of_ae (volume.ae_ne y)] with q hq
    simp [bin, polygon, h0, hq]
  · let δ := fun n : ℕ => 1 / ((n : ℝ) + 1)
    let S := fun n => (G n).filter (fun y => y ∈ thickening (δ n) W)
    have hcover (n : ℕ) : ∀ x ∈ W, ∃ y ∈ S n, dist x y < δ n := by
      intro x hx
      obtain ⟨y, hy, hd⟩ := (hg n).2 x hx.2
      exact ⟨y, Finset.mem_filter.mpr ⟨hy, mem_thickening_iff.mpr ⟨x, hx, by rwa [dist_comm]⟩⟩, hd⟩
    refine ⟨fun n => objective R f (bin (polygon (S n))), ?_, fun n => ?_⟩
    · refine loss_tendsto R hf hb (fun n => convex_convexHull ℝ (S n : Set Plane))
        (fun n => ((S n).finite_toSet.isCompact_convexHull ℝ).isClosed)
        ⟨isClosed_closure.inter isClosed_closedBall, fun ε hε => ?_⟩
      filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)] with n hn
      refine ⟨fun x hx => ?_, fun y hy => ?_⟩
      · obtain ⟨y, hy, hxy⟩ := hcover n x hx
        exact ⟨y, subset_convexHull ℝ _ hy, hxy.trans hn⟩
      · obtain ⟨x, hx, hxy⟩ := mem_thickening_iff.mp
          (convexHull_min (fun _ h => (Finset.mem_filter.mp h).2)
            ((ht.2.closure.inter (convex_closedBall _ _)).thickening _) hy)
        exact ⟨x, hx, hxy.trans hn⟩
    · obtain ⟨y, hy, -⟩ := hcover n z hz
      exact (stage_spec R f hg n).2 (S n) (Finset.filter_subset _ _) ⟨y, hy⟩

theorem OMA.solution : type_of% @OMA.S_mo_101589_c2.main := by
  classical
  refine ⟨fun R => ?_, ?_, fun N p v _ _ T => ?_⟩
  · have h (n : ℕ) := (isCompact_closedBall (0 : Plane) (radius R)).finite_cover_balls
      (Nat.one_div_pos_of_nat (n := n))
    choose s h1 h2 h3 using h
    exact ⟨fun n => (h2 n).toFinset, fun n => ⟨by simpa using h1 n, fun x hx => by simpa using h3 n hx⟩⟩
  · intro R f hf hb _ G hg A
    choose U hU hUb using fun n => (stage_spec R f hg n).1
    have hc (n) : IsClosed (stage R f (G n)) := hU n ▸ (U n).isCompact.isClosed
    have hv (n) : Convex ℝ (A n) := convex_convexHull ℝ _
    refine ⟨?_, fun φ K hφ hK => ?_⟩
    · obtain ⟨V, -, φ, hφ, h⟩ := (NonemptyCompacts.isCompact_subsets_of_isCompact
        (isCompact_closedBall (0 : Plane) (radius R))).tendsto_subseq hUb
      refine ⟨φ, V, hφ, V.isCompact.isClosed, fun ε hε => ?_⟩
      filter_upwards [Metric.tendsto_nhds.1 h ε hε] with n hn
      rw [NonemptyCompacts.dist_eq] at hn
      have hfin : hausdorffEDist (U (φ n) : Set Plane) V ≠ ⊤ := edist_ne_top (U (φ n)) V
      rw [show (A ∘ φ) n = U (φ n) from (hU _).symm]
      refine ⟨fun x hx => ?_, fun y hy => exists_dist_lt_of_hausdorffDist_lt hy hn hfin⟩
      simpa only [dist_comm, Function.comp_apply] using exists_dist_lt_of_hausdorffDist_lt' hx hn hfin
    · have hK' := near_convex (fun n => hv (φ n)) hK
      have hl := loss_tendsto R hf hb (fun n => hv (φ n)) (fun n => hc (φ n)) hK
      have hmin (t) (ht : IsConvexBinary t) : objective R f (bin K) ≤ objective R f t := by
        obtain ⟨u, hu, hle⟩ := approximation R f hf hb hg t ht
        exact le_of_tendsto_of_tendsto' hl (hu.comp hφ.tendsto_atTop) fun n => hle (φ n)
      refine ⟨bin_binary K hK', ?_, hmin⟩
      obtain ⟨u, hu, hle⟩ := approximation R f hf hb hg _ (bin_binary K hK')
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
        (fun n => hmin _ (bin_binary _ (hv n))) hle
  · let F := fun I : Finset (Fin N) => discreteCost p v (polygon (I.image p))
    let J := Finset.univ.filter (fun i => p i ∈ polygon T)
    have h : polygon (J.image p) ⊆ polygon T :=
      convexHull_min (by simp [J, subset_def]) (convex_convexHull ℝ _)
    have hm (i) : p i ∈ polygon (J.image p) ↔ p i ∈ polygon T :=
      ⟨fun hi => h hi, fun hi => subset_convexHull ℝ _ (Finset.mem_image_of_mem p (by simpa [J]))⟩
    refine ((scan_spec F ∅ Finset.univ.powerset.toList).2 J (by simp)).trans_eq ?_
    simp only [F, discreteCost, hm]

end
