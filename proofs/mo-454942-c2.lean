import OMAStatements.S_mo_454942_c2

open Filter Topology Metric
open scoped ComplexConjugate NNReal ENNReal
namespace OMA.S_mo_454942_c2

variable {r : ℝ} {S : Set ℂ}

private lemma gap_pos (k : ℕ) : 0 < gap k := by
  unfold gap
  positivity

private lemma radii (hr : 0 < r) (k : ℕ) :
    0 ≤ inner r k ∧ inner r k < outer r k ∧ outer r k < r := by
  have hg : gap k ≤ 1 := by
    unfold gap
    exact (div_le_self zero_le_one (by simp))
  have h₁ : 0 ≤ inner r k := mul_nonneg hr.le (sub_nonneg.mpr hg)
  have h₂ : inner r k < r := by
    unfold inner
    nlinarith [mul_pos hr (gap_pos k)]
  unfold outer
  exact ⟨h₁, by linarith, by linarith⟩

private lemma ratio_bounds (hr : 0 < r) (k : ℕ) :
    0 ≤ ratio r k ∧ ratio r k < 1 := by
  obtain ⟨hu, huv, -⟩ := radii hr k
  have hv := hu.trans_lt huv
  exact ⟨div_nonneg hu hv.le, (div_lt_one hv).mpr huv⟩

private lemma cover {z : ℂ} (hz : ‖z‖ < r) {d : ℝ} (hd : 0 < d) :
    ∃ k, ‖z‖ ≤ inner r k ∧ gap k ≤ d := by
  have hg : Tendsto gap atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hi : Tendsto (inner r) atTop (𝓝 r) := by
    simpa using! (tendsto_const_nhds (x := r)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hg)
  exact ((hi.eventually (le_mem_nhds hz)).and (hg.eventually (ge_mem_nhds hd))).exists

private lemma geometric (hr : 0 < r) {k : ℕ} {z : ℂ} (hz : ‖z‖ ≤ inner r k)
    {a : ℕ → ℤ} {B : ℝ} (hb : ∀ i, ‖a i‖ * outer r k ^ i ≤ B) (i : ℕ) :
    ‖(a i : ℂ) * z ^ i‖ ≤ B * ratio r k ^ i := by
  obtain ⟨hu, huv, -⟩ := radii hr k
  have hv := (hu.trans_lt huv).ne'
  rw [norm_mul, norm_pow, Complex.norm_intCast, ← Int.norm_eq_abs]
  calc
    _ ≤ ‖a i‖ * inner r k ^ i :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz _) (norm_nonneg _)
    _ = (‖a i‖ * outer r k ^ i) * ratio r k ^ i := by
      rw [mul_assoc, ← mul_pow, ratio, mul_div_cancel₀ _ hv]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hb i) (pow_nonneg (ratio_bounds hr k).1 _)

private lemma analytic_series (a : ℕ → ℤ)
    (hs : ∀ z : ℂ, ‖z‖ < r → Summable (fun i => (a i : ℂ) * z ^ i)) :
    AnalyticOnNhd ℂ (fun z : ℂ => ∑' i, (a i : ℂ) * z ^ i) (ball 0 r) := by
  intro z hz
  rw [mem_ball, dist_zero_right] at hz
  obtain ⟨t, ht, htr⟩ := exists_between hz
  have ht0 := (norm_nonneg z).trans_lt ht
  let p := FormalMultilinearSeries.ofScalars ℂ (fun i => (a i : ℂ))
  let u : ℝ≥0 := ⟨t, ht0.le⟩
  have hrad : (u : ℝ≥0∞) ≤ p.radius := by
    apply p.le_radius_of_summable_norm
    have hs' := (hs (t : ℂ) (by simpa [Complex.norm_real, abs_of_pos ht0] using htr)).norm
    simpa only [p, FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0, u] using! hs'
  have hm : edist z 0 < p.radius := by
    apply lt_of_lt_of_le _ hrad
    rw [edist_nndist, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nndist, dist_zero_right]
    exact ht
  have h := (p.hasFPowerSeriesOnBall ((bot_le : (0 : ℝ≥0∞) ≤ edist z 0).trans_lt hm)).analyticAt_of_mem
    (show z ∈ eball 0 p.radius from hm)
  change AnalyticAt ℂ (FormalMultilinearSeries.ofScalarsSum (fun i => (a i : ℂ))) z at h
  simpa only [FormalMultilinearSeries.ofScalarsSum_eq_tsum, smul_eq_mul] using h

private lemma choose_bound (hr : 0 < r) (a : ℕ → ℤ) (f : ℂ → ℂ)
    (hs : ∀ z : ℂ, ‖z‖ < r → Summable (fun i => (a i : ℂ) * z ^ i))
    (hc : ContinuousOn f (ball 0 r))
    (hzero : ∀ z : ℂ, z ∈ S ↔ ‖z‖ < r ∧ f z = 0) (k : ℕ) :
    ∃ m : ℕ, (∀ i, ‖a i‖ * outer r k ^ i ≤ (m : ℝ)) ∧
      ∀ z : ℂ, ‖z‖ ≤ inner r k → (∀ y ∈ S, gap k ≤ dist z y) → gap m ≤ ‖f z‖ := by
  obtain ⟨hu, huv, hvr⟩ := radii hr k
  have hv := hu.trans_lt huv
  have hsum : Summable (fun i => ‖a i‖ * outer r k ^ i) := by
    have h := (hs (outer r k : ℂ)
      (by simpa [Complex.norm_real, abs_of_pos hv] using hvr)).norm
    simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv,
      Complex.norm_intCast, Int.norm_eq_abs] using h
  obtain ⟨b, hb⟩ := exists_nat_gt (∑' i, ‖a i‖ * outer r k ^ i)
  have bound : ∀ i, ‖a i‖ * outer r k ^ i ≤ (b : ℝ) :=
    fun i => (hsum.le_tsum i (fun j _ => mul_nonneg (norm_nonneg _) (pow_nonneg hv.le j))).trans hb.le
  let K := closedBall (0 : ℂ) (inner r k) ∩ ⋂ y ∈ S, {z : ℂ | gap k ≤ dist z y}
  have hK : IsCompact K := by
    apply (isCompact_closedBall _ _).inter_right
    exact isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_id.dist continuous_const)
  have sub : K ⊆ ball (0 : ℂ) r :=
    fun z hz => mem_ball.mpr ((mem_closedBall.mp hz.1).trans_lt (huv.trans hvr))
  have mem : ∀ z : ℂ, ‖z‖ ≤ inner r k → (∀ y ∈ S, gap k ≤ dist z y) → z ∈ K := by
    intro z hz hy
    exact ⟨by simpa using hz, Set.mem_iInter₂.mpr hy⟩
  by_cases hne : K.Nonempty
  · obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne (hc.mono sub).norm
    have hpos : 0 < ‖f x‖ := by
      apply norm_pos_iff.mpr
      intro hfx
      have hxS := (hzero x).mpr ⟨by simpa using sub hx, hfx⟩
      have bad : gap k ≤ dist x x := Set.mem_iInter₂.mp hx.2 x hxS
      exact (gap_pos k).not_ge (by simpa using bad)
    obtain ⟨l, hl⟩ := exists_nat_one_div_lt hpos
    refine ⟨max b l, fun i => (bound i).trans (by exact_mod_cast le_max_left b l), ?_⟩
    intro z hz hy
    have hle : gap (max b l) ≤ gap l := by
      unfold gap
      exact one_div_le_one_div_of_le (by positivity)
        (add_le_add_left (Nat.cast_le.mpr (le_max_right b l)) _)
    exact hle.trans (hl.le.trans (hmin (mem z hz hy)))
  · exact ⟨b, bound, fun z hz hy => (hne ⟨z, mem z hz hy⟩).elim⟩

private lemma necessary_tests (hr : 0 < r) (a : ℕ → ℤ) (f : ℂ → ℂ)
    (hs : ∀ z : ℂ, ‖z‖ < r → Summable (fun i => (a i : ℂ) * z ^ i))
    (hf : ∀ z : ℂ, ‖z‖ < r → HasSum (fun i => (a i : ℂ) * z ^ i) (f z))
    (hc : ContinuousOn f (ball 0 r))
    (hzero : ∀ z : ℂ, z ∈ S ↔ ‖z‖ < r ∧ f z = 0) : FiniteTests r S := by
  choose M hM hmin using choose_bound hr a f hs hc hzero
  refine ⟨M, fun N F => ⟨fun i => a i, ?_⟩⟩
  intro k _ n h z _
  refine ⟨fun i => hM k i, ?_⟩
  intro hz
  obtain ⟨-, huv, hvr⟩ := radii hr k
  have hzr := hz.trans_lt (huv.trans hvr)
  have he := norm_sub_le_of_geometric_bound_of_hasSum (ratio_bounds hr k).2
    (geometric hr hz (hM k)) (hf z hzr) n
  change (z ∈ S → ‖∑ i : Fin n, (a i : ℂ) * z ^ (i : ℕ)‖ ≤ _) ∧
    ((∀ y ∈ S, gap k ≤ dist z y) → gap (M k) ≤ ‖∑ i : Fin n, (a i : ℂ) * z ^ (i : ℕ)‖ + _)
  rw [Fin.sum_univ_eq_sum_range (fun i => (a i : ℂ) * z ^ i)]
  constructor
  · intro hzS
    simpa only [((hzero z).mp hzS).2, sub_zero] using he
  · intro hy
    apply (hmin k z hz hy).trans
    rw [norm_sub_rev] at he
    exact (sub_le_iff_le_add'.mp ((norm_sub_norm_le _ _).trans he))

/- 每个检验只依赖有限个离散坐标，因此定义一个闭集。第零层给出紧的
系数空间。有限交性质不需要预先选定任何相容的截断多项式。 -/
private lemma simultaneous (hr : 0 < r) (ht : FiniteTests r S) :
    ∃ (M : ℕ → ℕ) (a : ℕ → ℤ), ∀ k n z,
      Sample r S M k n z (fun i => a i) := by
  classical
  obtain ⟨M, good⟩ := ht
  let B (i : ℕ) := closedBall (0 : ℤ) ((M 0 : ℝ) / outer r 0 ^ i)
  have hB : IsCompact (Set.univ.pi B) := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  let T (t : ℕ × ℕ × ℂ) : Set (ℕ → ℤ) :=
    {a | Sample r S M t.1 t.2.1 t.2.2 (fun i => a i)}
  have hT : ∀ t, IsClosed (T t) := by
    rintro ⟨k, n, z⟩
    have hc : Continuous (fun a : ℕ → ℤ => fun i : Fin n => a i) :=
      continuous_pi fun i => continuous_apply i.val
    exact (isClosed_discrete {c : Fin n → ℤ | Sample r S M k n z c}).preimage hc
  suffices h : (Set.univ.pi B ∩ ⋂ t, T t).Nonempty by
    obtain ⟨a, -, ha⟩ := h
    exact ⟨M, a, fun k n z => Set.mem_iInter.mp ha (k, n, z)⟩
  apply hB.inter_iInter_nonempty T hT
  intro U
  let N := U.sup (fun t => max t.1 t.2.1)
  let F := U.image (fun t => t.2.2)
  obtain ⟨c, hc⟩ := good N F
  let a (i : ℕ) := if h : i < N then c ⟨i, h⟩ else 0
  refine ⟨a, ?_, ?_⟩
  · intro i _
    obtain ⟨hu, huv, -⟩ := radii hr 0
    have hv := pow_pos (hu.trans_lt huv) i
    rw [show B i = closedBall (0 : ℤ) ((M 0 : ℝ) / outer r 0 ^ i) from rfl,
      mem_closedBall, dist_zero_right, le_div_iff₀ hv]
    by_cases hi : i < N
    · have h := (hc 0 (Nat.zero_le N) N le_rfl 0 (Or.inl rfl)).1 ⟨i, hi⟩
      simpa [a, hi] using h
    · simp [a, hi]
  · refine Set.mem_iInter₂.mpr ?_
    rintro ⟨k, n, z⟩ ht
    have hkn : max k n ≤ N := Finset.le_sup (f := fun t : ℕ × ℕ × ℂ => max t.1 t.2.1) ht
    obtain ⟨hk, hn⟩ := max_le_iff.mp hkn
    have hz : z ∈ F := Finset.mem_image.mpr ⟨(k,n,z), ht, rfl⟩
    change Sample r S M k n z (fun i : Fin n => a i)
    have heq : (fun i : Fin n => a i) = (fun i => c (Fin.castLE hn i)) := by
      funext i
      exact dif_pos (i.isLt.trans_le hn)
    rw [heq]
    exact hc k hk n hn z (Or.inr hz)

private lemma sufficient (hr : 0 < r) (hS : ∀ z ∈ S, ‖z‖ < r)
    (hd : ∀ x : ℂ, ‖x‖ < r → ∃ d : ℝ, 0 < d ∧ ∀ y ∈ S, y ≠ x → d ≤ dist x y)
    (ht : FiniteTests r S) : IntegralZeroSet r S := by
  obtain ⟨M, a, ha⟩ := simultaneous hr ht
  have hb (k i : ℕ) : ‖a i‖ * outer r k ^ i ≤ (M k : ℝ) :=
    (ha k (i+1) 0).1 ⟨i, Nat.lt_succ_self i⟩
  have hs (z : ℂ) (hz : ‖z‖ < r) : Summable (fun i => (a i : ℂ) * z ^ i) := by
    obtain ⟨k, hk, -⟩ := cover hz zero_lt_one
    obtain ⟨hq, hq'⟩ := ratio_bounds hr k
    exact Summable.of_norm_bounded ((summable_geometric_of_lt_one hq hq').mul_left (M k : ℝ))
      (geometric hr hk (hb k))
  refine ⟨a, hs, fun z => ?_⟩
  let P (n : ℕ) := ∑ i ∈ Finset.range n, (a i : ℂ) * z ^ i
  let E (k n : ℕ) := (M k : ℝ) * ratio r k ^ n / (1 - ratio r k)
  have hE (k : ℕ) : Tendsto (E k) atTop (𝓝 0) := by
    obtain ⟨hq, hq'⟩ := ratio_bounds hr k
    simpa using! ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').const_mul
      (M k : ℝ)).div_const (1 - ratio r k)
  have test (k : ℕ) (hk : ‖z‖ ≤ inner r k) (n : ℕ) :
      (z ∈ S → ‖P n‖ ≤ E k n) ∧
      ((∀ y ∈ S, gap k ≤ dist z y) → gap (M k) ≤ ‖P n‖ + E k n) := by
    unfold P
    rw [← Fin.sum_univ_eq_sum_range]
    exact (ha k n z).2 hk
  constructor
  · intro hz
    obtain ⟨k, hk, -⟩ := cover (hS z hz) zero_lt_one
    have h := (hs z (hS z hz)).hasSum
    have hle := le_of_tendsto_of_tendsto' h.tendsto_sum_nat.norm (hE k)
      (fun n => (test k hk n).1 hz)
    exact ⟨hS z hz, (norm_le_zero_iff.mp hle) ▸ h⟩
  · rintro ⟨hz, hzero⟩
    by_contra hn
    obtain ⟨d, hd0, hd'⟩ := hd z hz
    obtain ⟨k, hk, hkd⟩ := cover hz hd0
    have far : ∀ y ∈ S, gap k ≤ dist z y :=
      fun y hy => hkd.trans (hd' y hy (by rintro rfl; contradiction))
    have hle := ge_of_tendsto' (hzero.tendsto_sum_nat.norm.add (hE k))
      (fun n => (test k hk n).2 far)
    exact (gap_pos (M k)).not_ge (by simpa using hle)

end OMA.S_mo_454942_c2

open OMA.S_mo_454942_c2

theorem OMA.solution : type_of% @OMA.S_mo_454942_c2.main := by
  intro r hr _ S hS
  constructor
  · rintro ⟨a, hs, hz⟩
    let f (z : ℂ) := ∑' i, (a i : ℂ) * z ^ i
    have hf (z : ℂ) (h : ‖z‖ < r) : HasSum (fun i => (a i : ℂ) * z ^ i) (f z) :=
      (hs z h).hasSum
    have hzero (z : ℂ) : z ∈ S ↔ ‖z‖ < r ∧ f z = 0 := by
      rw [hz]
      exact and_congr_right fun h =>
        ⟨fun h₀ => (hf z h).unique h₀, fun he => he ▸ hf z h⟩
    have han : AnalyticOnNhd ℂ f (ball 0 r) := analytic_series a hs
    have hconn : IsPreconnected (ball (0 : ℂ) r) := (convex_ball _ _).isPreconnected
    by_cases hall : S = {z : ℂ | ‖z‖ < r}
    · exact Or.inl hall
    right
    refine ⟨?_, ?_, necessary_tests hr a f hs hf han.continuousOn hzero⟩
    · intro z h
      obtain ⟨h₁, h₂⟩ := (hz z).mp h
      apply (hz _).mpr
      exact ⟨by simpa using h₁, by simpa using Complex.hasSum_conj'.mpr h₂⟩
    · intro x hx
      by_contra! hacc
      have hcl : x ∈ closure ({z | f z = 0} \ {x}) := by
        apply Metric.mem_closure_iff.mpr
        intro ε hε
        obtain ⟨y, hy, hyx, hdist⟩ := hacc ε hε
        exact ⟨y, ⟨((hzero y).mp hy).2, hyx⟩, hdist⟩
      have heq := han.eqOn_zero_of_preconnected_of_mem_closure hconn
        (show x ∈ ball (0 : ℂ) r by simpa using hx) hcl
      apply hall
      ext z
      exact ⟨hS z, fun h => (hzero z).mpr ⟨h, heq (by simpa using (show ‖z‖ < r from h))⟩⟩
  · rintro (rfl | ⟨-, hd, ht⟩)
    · refine ⟨fun _ => 0, ?_, ?_⟩
      · intro z _
        simp
      · intro z
        simp
    · exact sufficient hr hS hd ht
