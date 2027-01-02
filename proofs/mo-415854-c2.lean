import OMAStatements.S_mo_415854_c2

open Set Metric Filter Topology Finset
open scoped NNReal ENNReal
open OMA.S_mo_415854_c2
noncomputable section
namespace InverseGeom


variable {n : ℕ}

def slopeSum (n : ℕ) (x : ℂ) : ℂ :=
  ∑ i ∈ range n, (i : ℂ) * x ^ (i - 1)

def A (n : ℕ) : ℝ := (n : ℝ) * (n - 1) / 2

lemma Apos (hn : 1 < n) : 0 < A n := by
  have : 1 < (n : ℝ) := by exact_mod_cast hn
  unfold A
  exact div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)

lemma sumA (hn : 1 < n) : (∑ i ∈ range n, (i : ℝ)) = A n := by
  have h := congrArg (fun k : ℕ => (k : ℝ)) (sum_range_id_mul_two n)
  push_cast [Nat.cast_sub hn.le] at h
  exact (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr h

lemma geom_one (n : ℕ) : geom n 1 = n := by simp [geom]

lemma geom_deriv (n : ℕ) (x : ℂ) : HasDerivAt (geom n) (slopeSum n x) x :=
  HasDerivAt.fun_sum (A := fun i : ℕ => fun y : ℂ => y ^ i)
    (fun i _ => hasDerivAt_pow i x)

lemma geom_an (n : ℕ) (x : ℂ) : AnalyticAt ℂ (geom n) x :=
  (show Differentiable ℂ (geom n) from fun y => (geom_deriv n y).differentiableAt).analyticAt x

lemma at_one (hn : 1 < n) : slopeSum n 1 = (A n : ℂ) := by
  simp [slopeSum, ← sumA hn, Complex.ofReal_sum]

/- 在 1 的邻域内逐次乘 x，控制每一项相对其中心值的偏差。 -/
lemma pow_close {x : ℂ} (hx : ‖x - 1‖ < 1 / (4 * (n : ℝ))) (k : ℕ) (hk : k ≤ n) :
    ‖x ^ k - 1‖ ≤ 2 * k * ‖x - 1‖ ∧ 2 * k * ‖x - 1‖ ≤ 1 / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨h, h'⟩ := ih (by omega)
    have hnorm : ‖x ^ k‖ ≤ 2 := by
      have t := norm_sub_norm_le (x ^ k) 1
      rw [norm_one] at t
      linarith
    constructor
    · calc
        _ = ‖x ^ k * (x - 1) + (x ^ k - 1)‖ := by rw [pow_succ]; congr 1; ring
        _ ≤ ‖x ^ k * (x - 1)‖ + ‖x ^ k - 1‖ := norm_add_le _ _
        _ ≤ 2 * ‖x - 1‖ + 2 * k * ‖x - 1‖ := by
          rw [norm_mul]
          exact add_le_add (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)) h
        _ = _ := by push_cast; ring
    · have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have ht := (lt_div_iff₀ (show 0 < 4 * (n : ℝ) by positivity)).mp hx
      have hk' : ((k+1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hk
      nlinarith [mul_le_mul_of_nonneg_right hk' (norm_nonneg (x - 1))]

lemma slope_close (hn : 1 < n) {x : ℂ} (hx : x ∈ ball (1 : ℂ) (1 / (4 * (n : ℝ)))) :
    ‖slopeSum n x - (A n : ℂ)‖ ≤ A n / 2 := by
  rw [mem_ball, dist_eq_norm] at hx
  rw [← at_one hn, slopeSum, slopeSum, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ range n, (i : ℝ) * (1 / 2) := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨h, h'⟩ := pow_close hx (i-1) (by have := mem_range.mp hi; omega)
      rw [← mul_sub, one_pow, norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (h.trans h') (by positivity)
    _ = A n / 2 := by rw [← sum_mul, sumA hn]; ring


lemma local_branch (hn : 1 < n) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (closedBall (n : ℂ) (((n : ℝ) - 1) / 32)) ∧
      (∀ᶠ x in 𝓝 (1 : ℂ), f (geom n x) = x) ∧
      (∀ᶠ z in 𝓝 (n : ℂ), geom n (f z) = z) := by
  have ha := Apos hn
  have hne : (A n : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  let L := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (A n : ℂ) hne)
  let c : ℝ≥0 := ⟨A n / 2, by positivity⟩
  let s := ball (1 : ℂ) (1 / (4 * (n : ℝ)))
  have hs : IsOpen s := isOpen_ball
  have hL : (↑(‖(L.symm : ℂ →L[ℂ] ℂ)‖₊⁻¹) : ℝ) = A n := by
    change (‖ContinuousLinearMap.toSpanSingleton ℂ ((A n : ℂ)⁻¹)‖ : ℝ)⁻¹ = A n
    rw [ContinuousLinearMap.norm_toSpanSingleton, norm_inv, inv_inv,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  have hc : Subsingleton ℂ ∨ c < ‖(L.symm : ℂ →L[ℂ] ℂ)‖₊⁻¹ := by
    right
    change (A n / 2 : ℝ) < ↑(‖(L.symm : ℂ →L[ℂ] ℂ)‖₊⁻¹)
    rw [hL]
    linarith
  have hap : ApproximatesLinearOn (geom n) (L : ℂ →L[ℂ] ℂ) s c := by
    intro x hx y hy
    refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f' := fun t => ContinuousLinearMap.toSpanSingleton ℂ (slopeSum n t))
      (fun t _ => (geom_deriv n t).hasFDerivAt.hasFDerivWithinAt) ?_
      (convex_ball _ _) hy hx
    intro t ht
    have he : ContinuousLinearMap.toSpanSingleton ℂ (slopeSum n t) - (L : ℂ →L[ℂ] ℂ) =
        ContinuousLinearMap.toSpanSingleton ℂ (slopeSum n t - (A n : ℂ)) := by
      apply ContinuousLinearMap.ext
      intro u
      change u * slopeSum n t - u * (A n : ℂ) = u * (slopeSum n t - (A n : ℂ))
      ring
    rw [he, ContinuousLinearMap.norm_toSpanSingleton]
    exact slope_close hn ht
  let e := hap.toOpenPartialHomeomorph (geom n) s hc hs
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hb : closedBall (1 : ℂ) (1 / (8 * (n : ℝ))) ⊆ s :=
    closedBall_subset_ball (by gcongr; linarith)
  have ht : closedBall (n : ℂ) (((n : ℝ) - 1) / 32) ⊆ e.target := by
    have h := hap.closedBall_subset_target hc hs (by positivity) hb
    rw [geom_one, hL, show (c : ℝ) = A n / 2 from rfl,
      show (A n - A n / 2) * (1 / (8 * (n : ℝ))) = ((n : ℝ) - 1) / 32 by
        unfold A; field_simp; ring] at h
    exact h
  have h1 : (1 : ℂ) ∈ e.source := mem_ball_self (by positivity : 0 < 1 / (4 * (n : ℝ)))
  refine ⟨e.symm, ?_, ?_, ?_⟩
  · intro z hz
    have hz' := ht hz
    have hd : slopeSum n (e.symm z) ≠ 0 := by
      intro h
      have hh := slope_close hn (show e.symm z ∈ s from e.map_target hz')
      rw [h, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha] at hh
      linarith
    exact (e.hasDerivAt_symm hz' hd (geom_deriv n (e.symm z))).differentiableAt.differentiableWithinAt
  · filter_upwards [e.open_source.mem_nhds h1] with x hx
    exact e.left_inv hx
  · have hmem : (n : ℂ) ∈ e.target := geom_one n ▸
      (show geom n 1 ∈ e.target from e.map_source h1)
    filter_upwards [e.open_target.mem_nhds hmem] with z hz
    exact e.right_inv hz


/- 将局部反函数的 Taylor 展开延拓到该级数自身的整个收敛圆。 -/
lemma series (hn : 1 < n) :
    ∃ (g : ℂ → ℂ) (p : FormalMultilinearSeries ℂ ℂ ℂ),
      HasFPowerSeriesOnBall g p (n : ℂ) p.radius ∧
      (∀ᶠ x in 𝓝 (1 : ℂ), g (geom n x) = x) ∧
      (∀ᶠ z in 𝓝 (n : ℂ), geom n (g z) = z) ∧
      (n = 2 → p.radius = ⊤) ∧
      ENNReal.ofReal (((n : ℝ) - 1) / 32) ≤ p.radius := by
  by_cases hn2 : n = 2
  · subst n
    let f : ℂ → ℂ := fun z => z - 1
    have hd : Differentiable ℂ f := differentiable_id.sub_const 1
    have hp := hd.hasFPowerSeriesOnBall ((2 : ℕ) : ℂ) (R := 1) zero_lt_one
    have he := top_unique hp.r_le
    refine ⟨f, _, ?_, ?_, ?_, fun _ => he, ?_⟩
    · exact hp.mono hp.radius_pos he.le
    · exact Eventually.of_forall fun x => by simp [geom, sum_range_succ, f]
    · exact Eventually.of_forall fun z => by simp [geom, sum_range_succ, f]
    · rw [he]; exact le_top
  obtain ⟨f, hd, hl, hr⟩ := local_branch hn
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  let R : ℝ≥0 := ⟨((n : ℝ) - 1) / 32, by linarith⟩
  have hR : 0 < R := by change (0 : ℝ) < ((n : ℝ) - 1) / 32; linarith
  let p := cauchyPowerSeries f (n : ℂ) R
  have hp : HasFPowerSeriesOnBall f p (n : ℂ) R := hd.hasFPowerSeriesOnBall hR
  let g := fun z : ℂ => p.sum (z - n)
  have hg : HasFPowerSeriesOnBall g p (n : ℂ) p.radius := by
    simpa only [zero_add] using (p.hasFPowerSeriesOnBall hp.radius_pos).comp_sub (n : ℂ)
  have he : f =ᶠ[𝓝 (n : ℂ)] g := by
    filter_upwards [eball_mem_nhds (n : ℂ) hp.r_pos] with z hz
    exact (hp.hasSum_sub hz).tsum_eq.symm
  refine ⟨g, p, hg, ?_, ?_, fun h => (hn2 h).elim, ?_⟩
  · have ht : Tendsto (geom n) (𝓝 1) (𝓝 (n : ℂ)) := by
      simpa only [geom_one] using (geom_deriv n 1).continuousAt.tendsto
    filter_upwards [hl, ht.eventually he] with x hx hx'
    exact hx'.symm.trans hx
  · filter_upwards [hr, he] with z hz hz'
    rwa [← hz']
  · rw [show ENNReal.ofReal (((n : ℝ) - 1) / 32) = (R : ℝ≥0∞) from ENNReal.ofReal_coe_nnreal (p := R)]
    exact hp.r_le

lemma shift_norm (z : ℂ) (a : ℝ) (ha : 0 ≤ a) (hle : a ≤ z.re) :
    ‖z - a‖ ≤ ‖z‖ := by
  have h : ‖z - a‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    nlinarith
  nlinarith [norm_nonneg z]

/- 每条从 0 通往 n 次单位根的线段的像都落在以 n 为心、半径 n 的闭圆盘内。 -/
lemma radial_bound {u : ℂ} (hu : u ^ n = 1) (hnorm : ‖u‖ = 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (geom n (t * u)) (n : ℂ) ≤ (n : ℝ) := by
  let x : ℂ := t * u
  by_cases hx : x = 1
  · change dist (geom n x) _ ≤ _
    rw [hx, geom_one, dist_self]; positivity
  have h0 := ht.1
  have h1 := ht.2
  have hs : (∑ i ∈ range n, t ^ i) ≤ (n : ℝ) := by
    calc
      _ ≤ ∑ _i ∈ range n, (1 : ℝ) := sum_le_sum fun i _ => pow_le_one₀ h0 h1
      _ = _ := by simp
  have hle : 1 - t ^ n ≤ (n : ℝ) * (1 - t) := by
    have h := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr h1)
    linarith [geom_sum_mul t n]
  have hxre : x.re ≤ t := by
    apply (Complex.re_le_norm x).trans
    simp [x, hnorm, Real.norm_of_nonneg h0]
  have ha : 1 - t ^ n ≤ ((n : ℂ) * (1 - x)).re := by
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, Complex.sub_re,
      Complex.one_re, zero_mul, sub_zero]
    exact hle.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have he : ((n : ℂ) - geom n x) * (1 - x) =
      (n : ℂ) * (1 - x) - ((1 - t ^ n : ℝ) : ℂ) := by
    have hp : x ^ n = (t : ℂ) ^ n := by simp [x, mul_pow, hu]
    have h : geom n x * (x - 1) = x ^ n - 1 := geom_sum_mul x n
    rw [hp] at h
    push_cast
    linear_combination h
  rw [dist_comm, dist_eq_norm]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hx)))
  rw [← norm_mul, he]
  simpa only [norm_mul, Complex.norm_natCast] using
    shift_norm ((n : ℂ) * (1 - x)) (1 - t ^ n) (sub_nonneg.mpr (pow_le_one₀ h0 h1)) ha


variable {g : ℂ → ℂ} {R : ℝ≥0∞}

lemma continue_left (hg : AnalyticOnNhd ℂ g (eball (n : ℂ) R))
    (hl : ∀ᶠ x in 𝓝 (1 : ℂ), g (geom n x) = x)
    {S : Set ℂ} (hs : IsPreconnected S) (h1 : 1 ∈ S)
    (hm : MapsTo (geom n) S (eball (n : ℂ) R)) :
    EqOn (g ∘ geom n) id S := by
  have ha : AnalyticOnNhd ℂ (g ∘ geom n) S :=
    fun x hx => (hg _ (hm hx)).comp (geom_an n x)
  exact ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id hs h1 hl

def raySeg (u : ℂ) : Set ℂ :=
  (fun t : ℝ => (t : ℂ) * u) '' Set.Icc (0 : ℝ) 1

lemma segment_info (u : ℂ) : IsPreconnected (raySeg u) ∧ 0 ∈ raySeg u ∧ u ∈ raySeg u := by
  refine ⟨isPreconnected_Icc.image _ (by fun_prop), ⟨0, by simp, by simp⟩,
    ⟨1, by simp, by simp⟩⟩

lemma on_ray (hR : (n : ℝ≥0∞) < R) {u : ℂ} (hu : u ^ n = 1) (hu' : ‖u‖ = 1) :
    MapsTo (geom n) (raySeg u) (eball (n : ℂ) R) := by
  rintro _ ⟨t, ht, rfl⟩
  rw [mem_eball, edist_dist]
  exact lt_of_le_of_lt ((ENNReal.ofReal_le_ofReal (radial_bound hu hu' ht)).trans_eq
    (ENNReal.ofReal_natCast n)) hR

lemma upper (hn : 2 < n) (hg : AnalyticOnNhd ℂ g (eball (n : ℂ) R))
    (hl : ∀ᶠ x in 𝓝 (1 : ℂ), g (geom n x) = x) : R ≤ (n : ℝ≥0∞) := by
  by_contra! hR
  have key : ∀ u : ℂ, u ^ n = 1 → ‖u‖ = 1 → u ≠ 1 → g 0 = u := by
    intro u hu hu' hne
    obtain ⟨hs, h0, h1⟩ := segment_info 1
    obtain ⟨ht, ht0, htu⟩ := segment_info u
    have hc := IsPreconnected.union 0 h0 ht0 hs ht
    have hm : MapsTo (geom n) (raySeg 1 ∪ raySeg u) (eball (n : ℂ) R) :=
      (on_ray hR (one_pow n) norm_one).union (on_ray hR hu hu')
    have he : g (geom n u) = u :=
      continue_left hg hl hc (Or.inl h1) hm (Or.inr htu)
    simpa [geom, geom_sum_eq hne, hu] using he
  have hn0 : n ≠ 0 := by omega
  obtain ⟨u, hu⟩ : ∃ u : ℂ, IsPrimitiveRoot u n := ⟨_, Complex.isPrimitiveRoot_exp n hn0⟩
  have hu1 := hu.ne_one (by omega)
  have hu2 : u ^ 2 ≠ 1 := hu.pow_ne_one_of_pos_of_lt (by decide) hn
  have h := key u hu.pow_eq_one (hu.norm'_eq_one hn0) hu1
  have h' := key (u ^ 2) (by rw [← pow_mul, Nat.mul_comm, pow_mul, hu.pow_eq_one, one_pow])
    (by rw [norm_pow, hu.norm'_eq_one hn0, one_pow]) hu2
  have he : u * u = u * 1 := by rw [← sq, ← h', h, mul_one]
  exact hu1 (mul_left_cancel₀ (hu.ne_zero hn0) he)

def realGeom (n : ℕ) (w : ℝ) : ℝ := ∑ i ∈ range n, w ^ i

lemma real_cast (n : ℕ) (w : ℝ) : geom n w = (realGeom n w : ℂ) := by
  simp [geom, realGeom, Complex.ofReal_sum]

lemma real_strict (hn : 1 < n) : StrictMonoOn (realGeom n) (Set.Ici 0) := by
  intro x hx y _ hxy
  exact sum_lt_sum (fun _ _ => pow_le_pow_left₀ hx hxy.le _)
    ⟨1, mem_range.mpr hn, by simpa using hxy⟩

lemma real_root (hn : 1 < n) {z : ℝ} (hz : 1 ≤ z) :
    ∃ w : ℝ, 0 ≤ w ∧ realGeom n w = z := by
  have hz0 : 0 ≤ z := by linarith
  have h0 : realGeom n 0 = 1 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    simp [realGeom, sum_range_succ']
  have h1 : z ≤ realGeom n z := by
    have h := single_le_sum (f := fun i => z ^ i) (fun i _ => pow_nonneg hz0 i)
      (mem_range.mpr hn)
    simpa [realGeom] using h
  have hc : Continuous (realGeom n) := by unfold realGeom; fun_prop
  obtain ⟨w, hw, he⟩ := intermediate_value_Icc hz0 hc.continuousOn
    (show z ∈ Set.Icc (realGeom n 0) (realGeom n z) from ⟨h0.symm ▸ hz, h1⟩)
  exact ⟨w, hw.1, he⟩


lemma real_inverse (hn : 1 < n) (hg : AnalyticOnNhd ℂ g (eball (n : ℂ) R))
    (hl : ∀ᶠ x in 𝓝 (1 : ℂ), g (geom n x) = x)
    (z : ℝ) (hz : 1 ≤ z) (hzR : (z : ℂ) ∈ eball (n : ℂ) R) :
    ∃ w : ℝ, 0 ≤ w ∧ geom n w = z ∧ g z = w ∧
      ∀ v : ℝ, 0 ≤ v → geom n v = z → v = w := by
  obtain ⟨w, hw, he⟩ := real_root hn hz
  have he' : geom n w = z := by rw [real_cast, he]
  have hm := (real_strict hn).monotoneOn
  have h1 : realGeom n 1 = n := by simp [realGeom]
  let S := Complex.ofReal '' Set.uIcc w 1
  have hs : IsPreconnected S := isPreconnected_uIcc.image _ Complex.continuous_ofReal.continuousOn
  have hmap : MapsTo (geom n) S (eball (n : ℂ) R) := by
    rintro _ ⟨x, hx, rfl⟩
    have hmem : realGeom n x ∈ Set.uIcc z (n : ℝ) := by
      rw [← he, ← h1]
      rcases Set.mem_uIcc.mp hx with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hx0 := hw.trans ha
        exact Set.mem_uIcc_of_le (hm hw hx0 ha) (hm hx0 (Set.mem_Ici.mpr (zero_le_one : (0 : ℝ) ≤ 1)) hb)
      · have hx0 := zero_le_one.trans ha
        exact Set.mem_uIcc_of_ge (hm (Set.mem_Ici.mpr (zero_le_one : (0 : ℝ) ≤ 1)) hx0 ha) (hm hx0 hw hb)
    rw [real_cast, mem_eball, edist_dist]
    rw [mem_eball, edist_dist] at hzR
    refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hzR
    rw [← Complex.ofReal_natCast, dist_eq_norm, dist_eq_norm, ← Complex.ofReal_sub,
      ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real]
    exact Real.dist_right_le_of_mem_uIcc hmem
  have hi := continue_left hg hl hs ⟨1, Set.right_mem_uIcc, Complex.ofReal_one⟩ hmap
  have hg' : g (geom n w) = w := hi ⟨w, Set.left_mem_uIcc, rfl⟩
  rw [he'] at hg'
  refine ⟨w, hw, he', hg', ?_⟩
  intro v hv hv'
  rw [real_cast] at hv'
  exact (real_strict hn).injOn hv hw ((Complex.ofReal_injective hv').trans he.symm)

end InverseGeom

open InverseGeom

theorem OMA.solution : type_of% @OMA.S_mo_415854_c2.main := by
  intro n hn
  obtain ⟨g, p, hp, hl, hr, ht, hlow⟩ := series hn
  have hg := hp.analyticOnNhd
  have h1 : g n = 1 := by simpa only [geom_one] using hl.self_of_nhds
  have hid : EqOn (geom n ∘ g) id (eball (n : ℂ) p.radius) := by
    have hc : AnalyticOnNhd ℂ (geom n ∘ g) (eball (n : ℂ) p.radius) :=
      fun z hz => (geom_an n _).comp (hg z hz)
    exact hc.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id
      (convex_eball _ _).isPreconnected (mem_eball_self hp.r_pos) hr
  refine ⟨g, p, hp, h1, ?_, ?_, real_inverse hn hg hl, ht, fun hn' => ⟨hlow, upper hn' hg hl⟩⟩
  · have hd : HasDerivAt (geom n) (A n : ℂ) (g n) := by
      rw [h1, ← at_one hn]
      exact geom_deriv n 1
    have hne : (A n : ℂ) ≠ 0 := by exact_mod_cast (Apos hn).ne'
    rw [(HasDerivAt.of_local_left_inverse hp.analyticAt.continuousAt hd hne hr).deriv]
    simp [A, inv_div]
  · intro z hz
    exact ⟨hid hz, Complex.hasSum_taylorSeries_on_eball hg.differentiableOn hz⟩

