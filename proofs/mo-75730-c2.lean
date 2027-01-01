import OMAStatements.S_mo_75730_c2

open Filter MeasureTheory Metric Set
open scoped Topology

namespace OMA.S_mo_75730_c2

variable {n : ℕ} {K : Set (Space n)} {p q : Param n}

private lemma score_cont : Continuous (score : Param n → ℝ) :=
  (ContinuousLinearMap.continuous_det.comp continuous_fst).abs

private lemma vol_eq (hp : 0 < score p) :
    volume (region p) = ENNReal.ofReal (score p)⁻¹ *
      volume (closedBall (0 : Space n) 1) := by
  have hd : p.1.det ≠ 0 := abs_pos.mp hp
  have he : region p = p.1 ⁻¹' ((fun x => x + p.2) ⁻¹' closedBall 0 1) := by
    ext x
    simp only [region, mem_ofPred_eq, mem_preimage, mem_closedBall, dist_zero_right]
  rw [he, Measure.addHaar_preimage_continuousLinearMap volume (f := p.1) hd,
    measure_preimage_add_right, abs_inv]
  rfl

private lemma vol_lt (hp : 0 < score p) (h : score p < score q) :
    volume (region q) < volume (region p) := by
  rw [vol_eq (hp.trans h), vol_eq hp]
  apply ENNReal.mul_lt_mul_left (measure_closedBall_pos volume _ one_pos).ne'
    measure_closedBall_lt_top.ne
  exact (ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hp)).2 (inv_strictAnti₀ hp h)

private lemma bounded_of_cover (hp : encloses K p) : Bornology.IsBounded K := by
  let e := p.1.toContinuousLinearEquivOfDetNeZero (abs_pos.mp hp.1)
  have hc := (isCompact_closedBall (0 : Space n) 1).image
    (show Continuous (fun x => e.symm (x - p.2)) by fun_prop)
  apply hc.isBounded.subset
  intro x hx
  refine ⟨p.1 x + p.2, ?_, ?_⟩
  · rw [mem_closedBall, dist_zero_right]
    exact hp.2 hx
  · dsimp only
    rw [add_sub_cancel_right]
    exact e.symm_apply_apply x

private lemma cover_of_bounded (hb : Bornology.IsBounded K) : ∃ p, encloses K p := by
  obtain ⟨R, hR, h⟩ := hb.exists_pos_norm_le
  let A : Space n →ₗ[ℝ] Space n := R⁻¹ • LinearMap.id
  refine ⟨(A.toContinuousLinearMap, 0), ?_, ?_⟩
  · change 0 < |LinearMap.det A|
    rw [show A = R⁻¹ • LinearMap.id from rfl, LinearMap.det_smul, LinearMap.det_id]
    positivity
  · intro x hx
    change ‖R⁻¹ • x + (0 : Space n)‖ ≤ 1
    rw [add_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR),
      inv_mul_le_iff₀ hR, mul_one]
    exact h x hx

private lemma cyl_convex (W : Op n) (c : Space n) : Convex ℝ (cylinder W c) := by
  have h := ((convex_closedBall (0 : Space n) (1 : ℝ)).linear_preimage
    W.toLinearMap).translate_preimage_left (-c)
  have he : cylinder W c =
      (fun x => x + -c) ⁻¹' (W.toLinearMap ⁻¹' closedBall 0 1) := by
    ext x
    simp [cylinder, mem_closedBall, sub_eq_add_neg]
  exact he.symm ▸ h

/- 沿横向拉伸，同时逐点固定交集。行列式可以任意大。 -/
private lemma large_score (hc : Convex ℝ K) (hne : K.Nonempty)
    (hi : ¬ (interior K).Nonempty) (hp : encloses K p) (b : ℝ) :
    ∃ q, K ⊆ region q ∧ b < score q := by
  have hs : vectorSpan ℝ K ≠ ⊤ := by
    intro he
    exact hi (hc.interior_nonempty_iff_affineSpan_eq_top.mpr
      ((AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty
        ℝ (Space n) (Space n) hne).mpr he))
  obtain ⟨v, hv⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hs)
  obtain ⟨f, hf, hk⟩ := Submodule.exists_le_ker_of_notMem hv.2
  obtain ⟨a, ha⟩ := hne
  let w := (|b| / score p) • ((f v)⁻¹ • v)
  have hw : f w = |b| / score p := by simp [w, hf]
  let T := LinearMap.transvection f w
  let q : Param n := ((p.1.toLinearMap.comp T).toContinuousLinearMap,
    p.1 a + p.2 - p.1 (T a))
  refine ⟨q, ?_, ?_⟩
  case refine_2 =>
    change b < |LinearMap.det (p.1.toLinearMap.comp T)|
    rw [LinearMap.det_comp, show T = LinearMap.transvection f w from rfl,
      LinearMap.transvection.det, hw, abs_mul]
    change b < score p * |1 + |b| / score p|
    have hp' := hp.1
    rw [abs_of_pos (show 0 < 1 + |b| / score p by positivity),
      mul_add, mul_one, mul_div_cancel₀ _ hp'.ne']
    exact (le_abs_self b).trans_lt (lt_add_of_pos_left _ hp')
  intro x hx
  have hfa : f (x - a) = 0 := hk (show x - a ∈ vectorSpan ℝ K from vsub_mem_vectorSpan ℝ hx ha)
  have hT : T x - T a = x - a := by
    rw [← map_sub, show T = LinearMap.transvection f w from rfl, LinearMap.transvection.apply,
      hfa, zero_smul, add_zero]
  have hA := congrArg p.1 hT
  rw [map_sub, map_sub] at hA
  change ‖p.1 (T x) + (p.1 a + p.2 - p.1 (T a))‖ ≤ 1
  rw [show p.1 (T x) + (p.1 a + p.2 - p.1 (T a)) =
      (p.1 (T x) - p.1 (T a)) + p.1 a + p.2 by abel, hA, sub_add_cancel]
  exact hp.2 hx

variable {W V : Op n} {c d : Space n} {R : ℝ} {G : ℕ → Finset (Space n)}
    {u a : ℕ → Param n} {m : ℕ}

/- 线性预处理。共同零方向会给出交集中的一条完整直线。 -/
private lemma left_inverse (hne : (cylinder W c ∩ cylinder V d).Nonempty)
    (hb : Bornology.IsBounded (cylinder W c ∩ cylinder V d)) :
    ∃ L : (Space n × Space n) →L[ℝ] Space n, Function.LeftInverse L (W.prod V) := by
  have hk : LinearMap.ker (W.prod V).toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    change (W v, V v) = ((0 : Space n), (0 : Space n)) at hv
    obtain ⟨hw, hv'⟩ := Prod.mk.inj hv
    obtain ⟨x, hx, hy⟩ := hne
    obtain ⟨r, hr, hbound⟩ := hb.exists_pos_norm_le
    by_contra hne'
    have hn := norm_pos_iff.mpr hne'
    let t := (2 * r + 1) / ‖v‖
    have ht : 0 < t := by unfold t; positivity
    have hmem : x + t • v ∈ cylinder W c ∩ cylinder V d := by
      constructor
      · change ‖W (x + t • v - c)‖ ≤ 1
        rw [add_sub_right_comm, map_add, map_smul, hw, smul_zero, add_zero]
        exact hx
      · change ‖V (x + t • v - d)‖ ≤ 1
        rw [add_sub_right_comm, map_add, map_smul, hv', smul_zero, add_zero]
        exact hy
    have h := (norm_sub_le (x + t • v) x).trans
      (add_le_add (hbound _ hmem) (hbound x ⟨hx, hy⟩))
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
      show t = (2 * r + 1) / ‖v‖ from rfl, div_mul_cancel₀ _ hn.ne'] at h
    linarith
  obtain ⟨L, hL⟩ := (W.prod V).toLinearMap.exists_leftInverse_of_injective hk
  exact ⟨L.toContinuousLinearMap, fun x => LinearMap.congr_fun hL x⟩

private lemma input_bound {x : Space n} (hx : x ∈ cylinder W c) :
    ‖W x‖ ≤ 1 + ‖W c‖ := by
  have h := (norm_add_le (W (x - c)) (W c)).trans
    (add_le_add_left (show ‖W (x - c)‖ ≤ 1 from hx) _)
  rwa [← map_add, sub_add_cancel] at h

private lemma radius_bound {L : (Space n × Space n) →L[ℝ] Space n}
    (hL : Function.LeftInverse L (W.prod V)) (x : Space n)
    (hx : x ∈ cylinder W c ∩ cylinder V d) : ‖x‖ ≤ radius W V c d L := by
  have h := L.le_opNorm ((W.prod V) x)
  rw [hL x, ContinuousLinearMap.prod_apply, Prod.norm_def] at h
  exact h.trans ((mul_le_mul_of_nonneg_left
    (max_le_max (input_bound hx.1) (input_bound hx.2)) (norm_nonneg L)).trans
      (le_add_of_nonneg_left zero_le_one))

private lemma setup_exists (hR : 0 < R) (hK : ∀ x ∈ K, ‖x‖ ≤ R) :
    ∃ G u, setup K R G u := by
  classical
  have hgrid (m : ℕ) : ∃ g : Finset (Space n), (∀ y ∈ g, y ∈ closedBall 0 R) ∧
      ∀ x ∈ closedBall (0 : Space n) R, ∃ y ∈ g, dist x y ≤ mesh m := by
    have he : 0 < mesh m := by unfold mesh; positivity
    obtain ⟨s, hs, hf, hc⟩ := (isCompact_closedBall (0 : Space n) R).finite_cover_balls he
    refine ⟨hf.toFinset, fun y hy => hs (hf.mem_toFinset.mp hy), ?_⟩
    intro x hx
    obtain ⟨y, hy⟩ := mem_iUnion.mp (hc hx)
    obtain ⟨hy', hyx⟩ := mem_iUnion.mp hy
    exact ⟨y, hf.mem_toFinset.mpr hy', (mem_ball.mp hyx).le⟩
  choose G hG using hgrid
  obtain ⟨s, hs⟩ := TopologicalSpace.exists_dense_seq (Param n)
  let u : ℕ → Param n := fun i => Nat.casesOn i 0 s
  refine ⟨G, u, hR, ?_, ?_, rfl, hG⟩
  · intro x hx
    rw [mem_closedBall, dist_zero_right]
    exact hK x hx
  · intro p
    refine closure_mono ?_ (hs p)
    rintro _ ⟨i, rfl⟩
    exact ⟨i + 1, rfl⟩

private lemma winner_exists (h0 : u 0 = 0) (m : ℕ) :
    ∃ p, winner W V c d G u m p := by
  classical
  let I := (Finset.range (m + 1)).filter fun i => passes W V c d G m (u i)
  have hI : I.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), ?_⟩⟩
    rw [h0]
    simp [passes]
  obtain ⟨i, hi, hmax⟩ := I.exists_max_image (fun i => score (u i)) hI
  obtain ⟨hi', hp⟩ := Finset.mem_filter.mp hi
  refine ⟨u i, ⟨i, Nat.le_of_lt_succ (Finset.mem_range.mp hi'), rfl⟩, hp, ?_⟩
  intro j hj hjp
  exact hmax j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj), hjp⟩)

/- 每个网点的安全余量既控制输入的漏检，也控制输出的外包误差。 -/
private lemma change_bound (A : Op n) (b x y : Space n) {δ : ℝ} (h : dist x y ≤ δ) :
    ‖A x + b‖ ≤ ‖A y + b‖ + ‖A‖ * δ := by
  calc
    _ = ‖(A y + b) + A (x - y)‖ := by rw [map_sub]; congr 1; abel
    _ ≤ ‖A y + b‖ + ‖A (x - y)‖ := norm_add_le _ _
    _ ≤ _ := add_le_add_right ((A.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (by rwa [dist_eq_norm] at h) (norm_nonneg _))) _

private lemma near_input {x y : Space n} (hx : x ∈ cylinder W c)
    (h : dist x y ≤ mesh m) : ‖W (y - c)‖ ≤ 1 + ‖W‖ * mesh m := by
  have h' := change_bound W (-(W c)) y x ((dist_comm y x).le.trans h)
  rw [map_sub]
  simp only [← sub_eq_add_neg] at h'
  exact h'.trans (add_le_add_left (by rw [← map_sub]; exact hx) _)

private lemma safe (hs : setup (cylinder W c ∩ cylinder V d) R G u)
    (hp : passes W V c d G m p) : cylinder W c ∩ cylinder V d ⊆ region p := by
  intro x hx
  obtain ⟨y, hy, h⟩ := (hs.2.2.2.2 m).2 x (hs.2.1 hx)
  exact (change_bound p.1 p.2 x y h).trans
    (hp y hy (near_input hx.1 h) (near_input hx.2 h))

/- 任何可行仿射参数缩放到严格可行后，网格检验在参数和步长的
   一个邻域内一致成立。球的紧性使这个邻域与网点无关。 -/
private lemma eventual_score (hs : setup (cylinder W c ∩ cylinder V d) R G u)
    (ha : ∀ m, winner W V c d G u m (a m))
    (hq : cylinder W c ∩ cylinder V d ⊆ region q) {b : ℝ} (hb : b < score q) :
    ∀ᶠ m in atTop, b < score (a m) := by
  have ht : Tendsto (fun t : ℝ => score (t • q)) (𝓝[<] 1) (𝓝 (score q)) := by
    have h : Continuous (fun t : ℝ => score (t • q)) :=
      score_cont.comp (continuous_id.smul continuous_const)
    simpa only [ContinuousWithinAt, one_smul] using h.continuousWithinAt (s := Iio 1) (x := 1)
  have ht0 : ∀ᶠ t : ℝ in 𝓝[<] 1, 0 < t :=
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds one_pos)
  have ht1 : ∀ᶠ t : ℝ in 𝓝[<] 1, t < 1 := self_mem_nhdsWithin
  obtain ⟨t, ht0, ht1, hbt⟩ := (ht0.and (ht1.and (ht.eventually (lt_mem_nhds hb)))).exists
  let U : Set ((Param n × ℝ) × Space n) :=
    {z | 1 + ‖W‖ * z.1.2 < ‖W (z.2 - c)‖ ∨
         1 + ‖V‖ * z.1.2 < ‖V (z.2 - d)‖ ∨
         ‖z.1.1.1 z.2 + z.1.1.2‖ + ‖z.1.1.1‖ * z.1.2 < 1}
  have ho : IsOpen U := by
    unfold U
    simp only [ofPred_or]
    apply IsOpen.union
    · apply isOpen_lt <;> fun_prop
    apply IsOpen.union <;> apply isOpen_lt <;> fun_prop
  have hub : {(t • q, (0 : ℝ))} ×ˢ closedBall (0 : Space n) R ⊆ U := by
    rintro ⟨z, x⟩ ⟨hz, _⟩
    obtain rfl : z = (t • q, (0 : ℝ)) := hz
    simp only [U, mem_ofPred_eq, mul_zero, add_zero]
    by_cases hx : 1 < ‖W (x - c)‖
    · exact Or.inl hx
    by_cases hy : 1 < ‖V (x - d)‖
    · exact Or.inr (Or.inl hy)
    right; right
    have h : ‖q.1 x + q.2‖ ≤ 1 := hq ⟨le_of_not_gt hx, le_of_not_gt hy⟩
    change ‖t • q.1 x + t • q.2‖ < 1
    rw [← smul_add, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
    exact (mul_le_of_le_one_right ht0.le h).trans_lt ht1
  obtain ⟨P, B, hP, _, hpt, hB, hpB⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_closedBall (0 : Space n) R) ho hub
  have hslice : IsOpen {p : Param n | (p, (0 : ℝ)) ∈ P} :=
    hP.preimage (continuous_id.prodMk continuous_const)
  obtain ⟨i, hi, hbi⟩ := hs.2.2.1.exists_mem_open
    (hslice.inter (isOpen_lt (continuous_const (y := b)) score_cont))
    ⟨t • q, hpt (mem_singleton _), hbt⟩
  have hm : Tendsto mesh atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hui : Tendsto (fun m => (u i, mesh m)) atTop (𝓝 (u i, 0)) :=
    tendsto_const_nhds.prodMk_nhds hm
  filter_upwards [eventually_ge_atTop i, hui.eventually (hP.mem_nhds hi)] with m him hmem
  refine lt_of_lt_of_le hbi ((ha m).2.2 i him ?_)
  intro y hy hw hv
  have hU : ((u i, mesh m), y) ∈ U := hpB ⟨hmem, hB ((hs.2.2.2.2 m).1 y hy)⟩
  exact ((hU.resolve_left (not_lt.mpr hw)).resolve_left (not_lt.mpr hv)).le

/- 交集中有一个闭球时，逐个方向比较中心和球面上的像，
   得到所有可行参数的统一界，包括行列式为零的参数。 -/
private lemma compact_params (hi : (interior K).Nonempty) :
    IsCompact {p : Param n | K ⊆ region p} := by
  obtain ⟨x, hx⟩ := hi
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  apply isCompact_iff_isClosed_bounded.mpr
  constructor
  · have he : {p : Param n | K ⊆ region p} =
        ⋂ y ∈ K, {p : Param n | ‖p.1 y + p.2‖ ≤ 1} := by
      ext p
      simp only [mem_ofPred_eq, mem_iInter]
      rfl
    rw [he]
    exact isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) continuous_const
  · apply isBounded_iff_forall_norm_le.mpr
    refine ⟨max (2 / r) (1 + (2 / r) * ‖x‖), ?_⟩
    intro p hp
    have hx' : ‖p.1 x + p.2‖ ≤ 1 := hp (interior_subset hx)
    have hA : ‖p.1‖ ≤ 2 / r := by
      apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
      intro y hy
      have hy' : ‖p.1 (x + r • y) + p.2‖ ≤ 1 := by
        apply hp
        apply hball
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs, abs_of_pos hr, hy, mul_one]
      have h := (norm_sub_le (p.1 (x + r • y) + p.2) (p.1 x + p.2)).trans
        (add_le_add hy' hx')
      rw [add_sub_add_right_eq_sub, map_add, add_sub_cancel_left, map_smul,
        norm_smul, Real.norm_eq_abs, abs_of_pos hr] at h
      rw [le_div_iff₀ hr, mul_comm]
      simpa only [one_add_one_eq_two] using h
    have hb : ‖p.2‖ ≤ 1 + (2 / r) * ‖x‖ := by
      have h := (norm_sub_le (p.1 x + p.2) (p.1 x)).trans (add_le_add hx'
        ((p.1.le_opNorm x).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))))
      rwa [add_sub_cancel_left] at h
    rw [Prod.norm_def]
    exact max_le_max hA hb

private lemma converge_volume (hp : 0 < score p)
    (ht : Tendsto (fun m => score (a m)) atTop (𝓝 (score p))) :
    Tendsto (fun m => volume (region (a m))) atTop (𝓝 (volume (region p))) := by
  rw [vol_eq hp]
  have hi := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (ht.inv₀ hp.ne')
  apply (ENNReal.Tendsto.mul_const hi (Or.inr measure_closedBall_lt_top.ne)).congr'
  filter_upwards [ht.eventually (lt_mem_nhds hp)] with m hm
  exact (vol_eq hm).symm

end OMA.S_mo_75730_c2

open OMA.S_mo_75730_c2

theorem OMA.solution : type_of% @OMA.S_mo_75730_c2.main := by
  intro n W V c d _ _ _ K hne
  refine ⟨⟨left_inverse hne, ?_⟩, ?_, ?_, ?_⟩
  · rintro ⟨L, hL⟩
    exact isBounded_iff_forall_norm_le.mpr ⟨radius W V c d L, radius_bound hL⟩
  · intro L hL
    apply setup_exists _ (radius_bound hL)
    unfold radius
    positivity
  · rintro hu ⟨p, hp⟩
    exact hu (bounded_of_cover hp)
  intro hb
  obtain ⟨q₀, hq₀⟩ := cover_of_bounded hb
  have hc : Convex ℝ K := (cyl_convex W c).inter (cyl_convex V d)
  refine ⟨⟨q₀, hq₀⟩, ?_, ?_⟩
  · intro hi p hp
    obtain ⟨q, hq, h⟩ := large_score hc hne hi hp (score p)
    exact ⟨q, ⟨hp.1.trans h, hq⟩, vol_lt hp.1 h⟩
  intro R G u hs
  refine ⟨winner_exists hs.2.2.2.1, ?_⟩
  intro a ha
  have hsafe (m : ℕ) : K ⊆ region (a m) := safe hs (ha m).2.1
  have hpos : ∀ᶠ m in atTop, 0 < score (a m) := eventual_score hs ha hq₀.2 hq₀.1
  refine ⟨hsafe, hpos.mono (fun m hm => ⟨hm, hsafe m⟩), ?_, ?_⟩
  · intro hi
    have hdiv : Tendsto (fun m => score (a m)) atTop atTop := by
      apply Filter.tendsto_atTop.mpr
      intro b
      obtain ⟨q, hq, h⟩ := large_score hc hne hi hq₀ b
      exact (eventual_score hs ha hq h).mono fun _ hm => hm.le
    have hinv : Tendsto (fun m => (score (a m))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hdiv
    have hz := ENNReal.Tendsto.mul_const
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hinv)
      (Or.inr (show volume (closedBall (0 : Space n) 1) ≠ ⊤ from measure_closedBall_lt_top.ne))
    rw [ENNReal.ofReal_zero, zero_mul] at hz
    apply hz.congr'
    filter_upwards [hpos] with m hm
    exact (vol_eq hm).symm
  intro hi
  obtain ⟨p, hp, φ, hφ, ht⟩ := (compact_params hi).tendsto_subseq (x := a) hsafe
  have ht' : Tendsto (fun m => score (a (φ m))) atTop (𝓝 (score p)) :=
    score_cont.continuousAt.tendsto.comp ht
  have hmax (q : Param n) (hq : K ⊆ region q) : score q ≤ score p := by
    by_contra! hlt
    obtain ⟨b, hpb, hbq⟩ := exists_between hlt
    have h := hφ.tendsto_atTop.eventually (eventual_score hs ha hq hbq)
    exact (not_le.mpr hpb) (ge_of_tendsto ht' (h.mono fun m hm => hm.le))
  have hpp := lt_of_lt_of_le hq₀.1 (hmax q₀ hq₀.2)
  refine ⟨p, ⟨hpp, hp⟩, ?_, ⟨φ, hφ, ht⟩, converge_volume hpp ?_⟩
  · intro q hq
    rw [vol_eq hpp, vol_eq hq.1]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (inv_anti₀ hq.1 (hmax q hq.2))) _
  · apply tendsto_order.mpr
    constructor
    · exact fun _ hl => eventual_score hs ha hp hl
    · intro b hb'
      exact Eventually.of_forall fun m => (hmax _ (hsafe m)).trans_lt hb'
