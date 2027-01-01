import OMAStatements.S_arxiv_2001_10447_c2

/-!
Self-contained proof of `arxiv-2001.10447-c2` (Kozlov-Lokharu-Wheeler,
*Nonexistence of subcritical solitary waves*):
1. Parent relative flow-force identity (3.3) via FTC on `I = I_1 + I_2 + I_3`.
2. Proposition 2.1 (`prop:ffff`): exact boundary conditions, partial derivatives of `Phi`
   (using `hasDerivAt_integral_of_dominated_loc_of_deriv_le` + FTC + bulk PDE), exact second
   derivatives, algebraic elimination (`eqn:killwp`, `eqn:wpwq`, `eqn:wp2`), inhomogeneous
   elliptic PDE (`eqn:inhom`), and homogeneous uniformly elliptic PDE (`eqn:elliptic`) with
   explicit uniformly bounded `b_1, b_2` vanishing when `H_pp = 0`.
3. Solitary-wave weak maximum principle on `R x [0, 1]` via the barrier
   `Psi(q, p) = Phi(q, p) + eps * (2 * exp(alpha) - exp(alpha * p))` and 1D directional
   second-derivative tests along `(0, 1 / hp)` and `(1, -hq / hp)`.
4. Sturm-Liouville integral identity via FTC and sign change `phi * phi_p < 0` on `(0, 1)`
   via extreme value theorem + MVT (+ Gronwall energy uniqueness if `phi` vanishes on `(0, p1)`).
5. Nonexistence contradiction in Theorem 1.3 (`t:main`) from `Phi >= 0` and uniform convergence
   of `exp(2 * tau * q) * Phi(q, p0)` to `a^2 * phi(p0) * phi_p(p0) / Hp(p0)^3 < 0`.
-/

namespace Arxiv200110447Proof

open Set Filter Topology

private lemma hasDerivAt_eq_zero_of_isLocalMin_local {g : ℝ → ℝ} {d : ℝ}
    (hmin : IsLocalMin g 0) (hg : HasDerivAt g d 0) : d = 0 :=
  hmin.hasDerivAt_eq_zero hg

/-- 1D second-derivative test: if `g` has a local minimum at `0`, `HasDerivAt g g' t` near `0`,
and `HasDerivAt g' d2 0`, then `0 ≤ d2`. -/
private lemma second_deriv_nonneg_of_isLocalMin {g g' : ℝ → ℝ} {d2 : ℝ}
    (hmin : IsLocalMin g 0)
    (h1 : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt g (g' t) t)
    (h2 : HasDerivAt g' d2 0) : 0 ≤ d2 := by
  by_contra hd
  push Not at hd
  have hg'0 : g' 0 = 0 := hmin.hasDerivAt_eq_zero h1.self_of_nhds
  have hslope : Tendsto (fun t : ℝ => t⁻¹ * (g' t - g' 0)) (𝓝[>] (0 : ℝ)) (𝓝 d2) := by
    have hs : Tendsto (slope g' 0) (𝓝[≠] (0 : ℝ)) (𝓝 d2) := hasDerivAt_iff_tendsto_slope.mp h2
    have hs' : Tendsto (slope g' 0) (𝓝[>] (0 : ℝ)) (𝓝 d2) :=
      hs.mono_left (nhdsWithin_mono 0 (fun t (ht : 0 < t) => ne_of_gt ht))
    refine hs'.congr (fun t => ?_)
    simp [slope_def_field, div_eq_inv_mul]
  have hneg_slope : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ * (g' t - g' 0) < 0 :=
    hslope.eventually (gt_mem_nhds hd)
  have hneg_g' : ∀ᶠ t in 𝓝[>] (0 : ℝ), g' t < 0 := by
    filter_upwards [hneg_slope, self_mem_nhdsWithin] with t hts htpos
    have hpos : 0 < t := htpos
    rw [hg'0, sub_zero] at hts
    nlinarith [inv_pos.mpr hpos, mul_inv_cancel₀ hpos.ne']
  have hmin_ev : ∀ᶠ t in 𝓝 (0 : ℝ), g 0 ≤ g t := hmin
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hneg_g'
  rw [Metric.eventually_nhds_iff] at h1 hmin_ev
  obtain ⟨δ1, hδ1, hb1⟩ := hneg_g'
  obtain ⟨δ2, hδ2, hb2⟩ := h1
  obtain ⟨δ3, hδ3, hb3⟩ := hmin_ev
  let δ := min δ1 (min δ2 δ3) / 2
  have hδpos : 0 < δ := by positivity
  have hδ_lt1 : δ < δ1 := by
    have : min δ1 (min δ2 δ3) ≤ δ1 := min_le_left _ _
    dsimp [δ]; linarith
  have hδ_lt2 : δ < δ2 := by
    have : min δ1 (min δ2 δ3) ≤ δ2 := (min_le_right _ _).trans (min_le_left _ _)
    dsimp [δ]; linarith
  have hδ_lt3 : δ < δ3 := by
    have : min δ1 (min δ2 δ3) ≤ δ3 := (min_le_right _ _).trans (min_le_right _ _)
    dsimp [δ]; linarith
  have hcont : ContinuousOn g (Icc 0 δ) := by
    intro t ht
    have hd_t : HasDerivAt g (g' t) t := hb2 (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2])
    exact hd_t.continuousAt.continuousWithinAt
  have hdiff : ∀ t ∈ Ioo 0 δ, HasDerivAt g (g' t) t ∧ g' t < 0 := fun t ht =>
    ⟨hb2 (by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; linarith [ht.2]),
     hb1 (by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; linarith [ht.2]) ht.1⟩
  obtain ⟨c, hc, hceq⟩ := exists_deriv_eq_slope g hδpos hcont
    (fun t ht => (hdiff t ht).1.differentiableAt.differentiableWithinAt)
  have hc_neg : deriv g c < 0 := by
    rw [(hdiff c hc).1.deriv]; exact (hdiff c hc).2
  have hle : g 0 ≤ g δ := hb3 (by rw [Real.dist_eq, sub_zero, abs_of_pos hδpos]; linarith)
  rw [hceq] at hc_neg
  have : 0 ≤ (g δ - g 0) / (δ - 0) := div_nonneg (sub_nonneg.mpr hle) (by linarith)
  linarith

/-- Conjunct 1: Parent relative flow-force identity (3.3). -/
private lemma parent_identity (h H hp Hp hq Ω : ℝ → ℝ) (R : ℝ)
    (hh : ContinuousOn h (Icc 0 1)) (hH : ContinuousOn H (Icc 0 1))
    (hhp : ContinuousOn hp (Icc 0 1)) (hHp : ContinuousOn Hp (Icc 0 1))
    (hhq : ContinuousOn hq (Icc 0 1)) (hΩ : ContinuousOn Ω (Icc 0 1))
    (hdh : ∀ p ∈ Ioo 0 1, HasDerivAt h (hp p) p)
    (hdH : ∀ p ∈ Ioo 0 1, HasDerivAt H (Hp p) p)
    (hpos : ∀ p ∈ Icc 0 1, 0 < hp p ∧ 0 < Hp p)
    (hbern : ∀ p ∈ Icc 0 1, -Ω p + Ω 1 + R = 1 / (2 * Hp p ^ 2) + H 1)
    (hh0 : h 0 = 0) (hH0 : H 0 = 0) :
    2 * (OMA.S_arxiv_2001_10447_c2.flowForce h hp hq Ω R -
      OMA.S_arxiv_2001_10447_c2.flowForce H Hp 0 Ω R) =
      -(h 1 - H 1) ^ 2 +
        ∫ p in (0 : ℝ)..1, (hp p - Hp p) ^ 2 / (hp p * Hp p ^ 2) - hq p ^ 2 / hp p := by
  let head : ℝ → ℝ := fun p => -Ω p + Ω 1 + R
  let I : ℝ → ℝ := fun p =>
    OMA.S_arxiv_2001_10447_c2.density (h p) (hp p) (hq p) (head p) -
      OMA.S_arxiv_2001_10447_c2.density (H p) (Hp p) 0 (head p)
  let G : ℝ → ℝ := fun p => -(h p - H p) ^ 2 + 2 * (H 1 - H p) * (h p - H p)
  let J : ℝ → ℝ := fun p => (hp p - Hp p) ^ 2 / (hp p * Hp p ^ 2) - hq p ^ 2 / hp p
  have hhead_c : ContinuousOn head (Icc 0 1) := (hΩ.neg.add continuousOn_const).add continuousOn_const
  have hhp_ne : ∀ p ∈ Icc 0 1, hp p ≠ 0 := fun p hp' => (hpos p hp').1.ne'
  have hHp_ne : ∀ p ∈ Icc 0 1, Hp p ≠ 0 := fun p hp' => (hpos p hp').2.ne'
  have hden1_c : ContinuousOn (fun p => OMA.S_arxiv_2001_10447_c2.density (h p) (hp p) (hq p) (head p)) (Icc 0 1) := by
    unfold OMA.S_arxiv_2001_10447_c2.density
    refine (((continuousOn_const.sub (hhq.pow 2)).div (continuousOn_const.mul (hhp.pow 2))
      (fun p hp' => mul_ne_zero (by norm_num) (pow_ne_zero 2 (hhp_ne p hp')))).sub hh |>.add hhead_c).mul hhp
  have hden2_c : ContinuousOn (fun p => OMA.S_arxiv_2001_10447_c2.density (H p) (Hp p) 0 (head p)) (Icc 0 1) := by
    unfold OMA.S_arxiv_2001_10447_c2.density
    refine (((continuousOn_const.sub continuousOn_const).div (continuousOn_const.mul (hHp.pow 2))
      (fun p hp' => mul_ne_zero (by norm_num) (pow_ne_zero 2 (hHp_ne p hp')))).sub hH |>.add hhead_c).mul hHp
  have hJ_c : ContinuousOn J (Icc 0 1) := by
    refine ((hhp.sub hHp).pow 2 |>.div (hhp.mul (hHp.pow 2))
      (fun p hp' => mul_ne_zero (hhp_ne p hp') (pow_ne_zero 2 (hHp_ne p hp')))).sub
      ((hhq.pow 2).div hhp hhp_ne)
  have hG_c : ContinuousOn G (Icc 0 1) := by
    refine ((hh.sub hH).pow 2).neg.add ((continuousOn_const.mul (continuousOn_const.sub hH)).mul (hh.sub hH))
  have hG_d : ∀ p ∈ Ioo 0 1, HasDerivAt G (2 * I p - J p) p := by
    intro p hp'
    have hpm : p ∈ Icc 0 1 := Ioo_subset_Icc_self hp'
    have hsub : HasDerivAt (fun x => h x - H x) (hp p - Hp p) p := (hdh p hp').sub (hdH p hp')
    have h1 := (hsub.pow 2).neg.add ((((hasDerivAt_const p (H 1)).sub (hdH p hp')).const_mul 2).mul hsub)
    refine h1.congr_deriv ?_
    have hbn := hbern p hpm
    have hhp0 := hhp_ne p hpm
    have hHp0 := hHp_ne p hpm
    dsimp [I, J, head, OMA.S_arxiv_2001_10447_c2.density]
    rw [hbn]
    field_simp [hhp0, hHp0]; ring
  have hI_int : IntervalIntegrable I MeasureTheory.volume 0 1 := by
    refine (hden1_c.sub hden2_c).intervalIntegrable_of_Icc (by norm_num)
  have hJ_int : IntervalIntegrable J MeasureTheory.volume 0 1 :=
    hJ_c.intervalIntegrable_of_Icc (by norm_num)
  have hftc : ∫ p in (0 : ℝ)..1, (2 * I p - J p) = G 1 - G 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hG_c hG_d ?_
    exact (hI_int.const_mul 2).sub hJ_int
  have hG1 : G 1 = -(h 1 - H 1) ^ 2 := by dsimp [G]; ring
  have hG0 : G 0 = 0 := by dsimp [G]; rw [hh0, hH0]; ring
  rw [intervalIntegral.integral_sub (hI_int.const_mul 2) hJ_int,
      intervalIntegral.integral_const_mul, hG1, hG0, sub_zero] at hftc
  have hdiff_eq : OMA.S_arxiv_2001_10447_c2.flowForce h hp hq Ω R -
      OMA.S_arxiv_2001_10447_c2.flowForce H Hp 0 Ω R = ∫ p in (0 : ℝ)..1, I p := by
    unfold OMA.S_arxiv_2001_10447_c2.flowForce
    exact (intervalIntegral.integral_sub
      (hden1_c.intervalIntegrable_of_Icc (by norm_num))
      (hden2_c.intervalIntegrable_of_Icc (by norm_num))).symm
  rw [hdiff_eq]
  change 2 * ∫ p in (0 : ℝ)..1, I p = -(h 1 - H 1) ^ 2 + ∫ p in (0 : ℝ)..1, J p
  linarith


private lemma prop_ffff_bounds_and_hom
    (hpv hqv Hpv Hppv wpv Φpv Φqv c0 M0 : ℝ)
    (hc0 : 0 < c0) (hM0 : 0 < M0)
    (hwp_eq : wpv = hpv - Hpv)
    (hpl : c0 ≤ hpv) (hpu : hpv ≤ M0)
    (hHl : c0 ≤ Hpv) (hHu : Hpv ≤ M0)
    (hqu : |hqv| ≤ M0) (hHppu : |Hppv| ≤ M0)
    (hwp2 : wpv ^ 2 = Hpv ^ 2 * hpv / 2 * (Φpv + Real.sqrt (Φpv ^ 2 + (Φpv * hqv - Φqv * hpv) ^ 2)))
    (lhs : ℝ)
    (hinhom : lhs - Hppv * (wpv - Hpv) / (Hpv ^ 3 * hpv) * Φpv =
      4 * Hppv * wpv ^ 2 / (Hpv ^ 4 * hpv ^ 2)) :
    let rv := Real.sqrt (Φpv ^ 2 + (Φpv * hqv - Φqv * hpv) ^ 2)
    let B1v := if rv = 0 then 0 else -hpv * (Φpv * hqv - Φqv * hpv) / rv
    let B2v := if rv = 0 then 0 else 1 + (Φpv + hqv * (Φpv * hqv - Φqv * hpv)) / rv
    let b1v := -2 * Hppv / (Hpv ^ 2 * hpv) * B1v
    let b2v := -(Hppv * (hpv - 2 * Hpv) / (Hpv ^ 3 * hpv) + 2 * Hppv / (Hpv ^ 2 * hpv) * B2v)
    let Mb := 2 * M0 ^ 2 / c0 ^ 3 + 3 * M0 ^ 2 / c0 ^ 4 + 2 * M0 * (2 + M0) / c0 ^ 3
    |b1v| ≤ Mb ∧ |b2v| ≤ Mb ∧ lhs + b1v * Φqv + b2v * Φpv = 0 := by
  intro rv B1v B2v b1v b2v Mb
  have hhp_pos : 0 < hpv := lt_of_lt_of_le hc0 hpl
  have hHp_pos : 0 < Hpv := lt_of_lt_of_le hc0 hHl
  have hB_eq : B1v * Φqv + B2v * Φpv = Φpv + rv := by
    by_cases hr0 : rv = 0
    · dsimp [B1v, B2v]; rw [if_pos hr0, if_pos hr0, hr0]
      have hsq0 : Φpv ^ 2 + (Φpv * hqv - Φqv * hpv) ^ 2 = 0 := by
        have := congrArg (· ^ 2) hr0
        rw [Real.sq_sqrt (by positivity), zero_pow (by norm_num)] at this
        exact this
      have hu0 : Φpv = 0 := by
        have h1 : Φpv ^ 2 ≤ 0 := by linarith [sq_nonneg (Φpv * hqv - Φqv * hpv)]
        exact sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg Φpv))
      rw [hu0]; ring
    · dsimp [B1v, B2v]; rw [if_neg hr0, if_neg hr0]
      have hsq : Φpv ^ 2 + (Φpv * hqv - Φqv * hpv) ^ 2 = rv ^ 2 :=
        (Real.sq_sqrt (by positivity)).symm
      field_simp [hr0]; linear_combination hsq
  have hB1_bd : |B1v| ≤ M0 := by
    by_cases hr0 : rv = 0
    · dsimp [B1v]; rw [if_pos hr0, abs_zero]; linarith
    · dsimp [B1v]; rw [if_neg hr0]
      have hr_pos : 0 < rv := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
      have hv_le : |Φpv * hqv - Φqv * hpv| ≤ rv := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg Φpv])
      calc |-hpv * (Φpv * hqv - Φqv * hpv) / rv|
          = hpv * (|Φpv * hqv - Φqv * hpv| / rv) := by
              rw [abs_div, abs_mul, abs_neg, abs_of_pos hhp_pos, abs_of_pos hr_pos, mul_div_assoc]
        _ ≤ M0 * 1 := mul_le_mul hpu ((div_le_one hr_pos).mpr hv_le) (by positivity) hM0.le
        _ = M0 := mul_one M0
  have hB2_bd : |B2v| ≤ 2 + M0 := by
    by_cases hr0 : rv = 0
    · dsimp [B2v]; rw [if_pos hr0, abs_zero]; linarith
    · dsimp [B2v]; rw [if_neg hr0]
      have hr_pos : 0 < rv := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
      have hu_le : |Φpv| ≤ rv := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (Φpv * hqv - Φqv * hpv)])
      have hv_le : |Φpv * hqv - Φqv * hpv| ≤ rv := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg Φpv])
      have htri : |(Φpv + hqv * (Φpv * hqv - Φqv * hpv)) / rv| ≤ 1 + M0 := by
        rw [abs_div, abs_of_pos hr_pos]
        have hnum : |Φpv + hqv * (Φpv * hqv - Φqv * hpv)| ≤ rv + M0 * rv := by
          have ha := abs_add_le Φpv (hqv * (Φpv * hqv - Φqv * hpv))
          rw [abs_mul] at ha
          exact ha.trans (add_le_add hu_le (mul_le_mul hqu hv_le (abs_nonneg _) hM0.le))
        calc |Φpv + hqv * (Φpv * hqv - Φqv * hpv)| / rv
            ≤ (rv + M0 * rv) / rv := div_le_div_of_nonneg_right hnum hr_pos.le
          _ = 1 + M0 := by field_simp [hr_pos.ne']
      calc |1 + (Φpv + hqv * (Φpv * hqv - Φqv * hpv)) / rv|
          ≤ |(1 : ℝ)| + |(Φpv + hqv * (Φpv * hqv - Φqv * hpv)) / rv| := abs_add_le _ _
        _ ≤ 1 + (1 + M0) := by rw [abs_one]; linarith
        _ = 2 + M0 := by ring
  have hc02 : c0 ^ 2 ≤ Hpv ^ 2 := pow_le_pow_left₀ hc0.le hHl 2
  have hc03 : c0 ^ 3 ≤ Hpv ^ 3 := pow_le_pow_left₀ hc0.le hHl 3
  have hb1_bd : |b1v| ≤ Mb := by
    have h1 : |b1v| ≤ 2 * M0 ^ 2 / c0 ^ 3 := by
      dsimp [b1v]; rw [abs_mul, abs_div, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (mul_pos (pow_pos hHp_pos 2) hhp_pos)]
      have hf : 2 * |Hppv| / (Hpv ^ 2 * hpv) ≤ 2 * M0 / (c0 ^ 2 * c0) :=
        div_le_div₀ (by positivity) (by linarith) (mul_pos (pow_pos hc0 2) hc0)
          (mul_le_mul hc02 hpl hc0.le (pow_pos hHp_pos 2).le)
      calc 2 * |Hppv| / (Hpv ^ 2 * hpv) * |B1v|
          ≤ 2 * M0 / (c0 ^ 2 * c0) * M0 := mul_le_mul hf hB1_bd (abs_nonneg _) (by positivity)
        _ = 2 * M0 ^ 2 / c0 ^ 3 := by ring
    dsimp [Mb]; linarith [show 0 ≤ 3 * M0 ^ 2 / c0 ^ 4 by positivity,
      show 0 ≤ 2 * M0 * (2 + M0) / c0 ^ 3 by positivity]
  have hb2_bd : |b2v| ≤ Mb := by
    have hdiff_bd : |hpv - 2 * Hpv| ≤ 3 * M0 := by
      rw [abs_le]; constructor <;> linarith
    have ht1 : |Hppv * (hpv - 2 * Hpv) / (Hpv ^ 3 * hpv)| ≤ 3 * M0 ^ 2 / c0 ^ 4 := by
      rw [abs_div, abs_mul, abs_of_pos (mul_pos (pow_pos hHp_pos 3) hhp_pos)]
      calc |Hppv| * |hpv - 2 * Hpv| / (Hpv ^ 3 * hpv)
          ≤ M0 * (3 * M0) / (c0 ^ 3 * c0) :=
            div_le_div₀ (by positivity) (mul_le_mul hHppu hdiff_bd (abs_nonneg _) hM0.le)
              (mul_pos (pow_pos hc0 3) hc0) (mul_le_mul hc03 hpl hc0.le (pow_pos hHp_pos 3).le)
        _ = 3 * M0 ^ 2 / c0 ^ 4 := by ring
    have ht2 : |2 * Hppv / (Hpv ^ 2 * hpv) * B2v| ≤ 2 * M0 * (2 + M0) / c0 ^ 3 := by
      rw [abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (mul_pos (pow_pos hHp_pos 2) hhp_pos)]
      have hf : 2 * |Hppv| / (Hpv ^ 2 * hpv) ≤ 2 * M0 / (c0 ^ 2 * c0) :=
        div_le_div₀ (by positivity) (by linarith) (mul_pos (pow_pos hc0 2) hc0)
          (mul_le_mul hc02 hpl hc0.le (pow_pos hHp_pos 2).le)
      calc 2 * |Hppv| / (Hpv ^ 2 * hpv) * |B2v|
          ≤ 2 * M0 / (c0 ^ 2 * c0) * (2 + M0) := mul_le_mul hf hB2_bd (abs_nonneg _) (by positivity)
        _ = 2 * M0 * (2 + M0) / c0 ^ 3 := by ring
    dsimp [b2v, Mb]; rw [abs_neg]
    linarith [abs_add_le (Hppv * (hpv - 2 * Hpv) / (Hpv ^ 3 * hpv))
      (2 * Hppv / (Hpv ^ 2 * hpv) * B2v), show 0 ≤ 2 * M0 ^ 2 / c0 ^ 3 by positivity]
  have hhom : lhs + b1v * Φqv + b2v * Φpv = 0 := by
    have hwp_B : wpv ^ 2 = Hpv ^ 2 * hpv / 2 * (B1v * Φqv + B2v * Φpv) := by
      rw [hB_eq]; exact hwp2
    have hsub_term : b1v * Φqv + b2v * Φpv =
        -(Hppv * (wpv - Hpv) / (Hpv ^ 3 * hpv) * Φpv) -
        4 * Hppv * wpv ^ 2 / (Hpv ^ 4 * hpv ^ 2) := by
      rw [hwp_B, hwp_eq]; dsimp [b1v, b2v]; field_simp [hhp_pos.ne', hHp_pos.ne']; ring
    rw [add_assoc, hsub_term]; linear_combination hinhom
  exact ⟨hb1_bd, hb2_bd, hhom⟩

/-- Conjunct 2: Proposition 2.1 (`prop:ffff`). -/
private lemma prop_ffff
    (h : ℝ → ℝ → ℝ) (H : ℝ → ℝ)
    (hp hq hpp hqp hqq : ℝ → ℝ → ℝ) (Hp Hpp : ℝ → ℝ)
    (c0 M0 : ℝ) (hc0 : 0 < c0) (hM0 : 0 < M0)
    (hh_c : ContinuousOn (fun x : ℝ × ℝ => h x.1 x.2) (univ ×ˢ Icc 0 1))
    (hH_c : ContinuousOn H (Icc 0 1))
    (hhp_c : ContinuousOn (fun x : ℝ × ℝ => hp x.1 x.2) (univ ×ˢ Icc 0 1))
    (hhq_c : ContinuousOn (fun x : ℝ × ℝ => hq x.1 x.2) (univ ×ˢ Icc 0 1))
    (hhpp_c : ContinuousOn (fun x : ℝ × ℝ => hpp x.1 x.2) (univ ×ˢ Icc 0 1))
    (hhqp_c : ContinuousOn (fun x : ℝ × ℝ => hqp x.1 x.2) (univ ×ˢ Icc 0 1))
    (hhqq_c : ContinuousOn (fun x : ℝ × ℝ => hqq x.1 x.2) (univ ×ˢ Icc 0 1))
    (hHp_c : ContinuousOn Hp (Icc 0 1))
    (hHpp_c : ContinuousOn Hpp (Icc 0 1))
    (hder : ∀ q : ℝ, ∀ p ∈ Ioo 0 1,
      HasDerivAt (h q) (hp q p) p ∧
      HasDerivAt H (Hp p) p ∧
      HasDerivAt (hp q) (hpp q p) p ∧
      HasDerivAt (fun q' => hp q' p) (hqp q p) q ∧
      HasDerivAt (hq q) (hqp q p) p ∧
      HasDerivAt (fun q' => hq q' p) (hqq q p) q ∧
      HasDerivAt Hp (Hpp p) p)
    (hbnd : ∀ q : ℝ, ∀ p ∈ Icc 0 1,
      c0 ≤ hp q p ∧ hp q p ≤ M0 ∧
      c0 ≤ Hp p ∧ Hp p ≤ M0 ∧
      |hq q p| ≤ M0 ∧ |Hpp p| ≤ M0)
    (hpde : ∀ q : ℝ, ∀ p ∈ Ioo 0 1,
      (1 + hq q p ^ 2) / hp q p ^ 2 * (hpp q p - Hpp p) -
        2 * (hq q p / hp q p) * hqp q p + hqq q p =
        Hpp p * hp q p / Hp p ^ 3 *
          (1 - Hp p ^ 3 * (1 + hq q p ^ 2) / hp q p ^ 3))
    (hbot : ∀ q : ℝ, h q 0 = 0 ∧ hq q 0 = 0)
    (hH0 : H 0 = 0) :
    ∃ (b1 b2 : ℝ → ℝ → ℝ) (Mb : ℝ), 0 ≤ Mb ∧
      (∀ q : ℝ, OMA.S_arxiv_2001_10447_c2.flowFlux hp hq Hp q 0 = 0) ∧
      (∀ (Ω : ℝ → ℝ) (R : ℝ), ContinuousOn Ω (Icc 0 1) →
        (∀ p ∈ Icc 0 1, -Ω p + Ω 1 + R = 1 / (2 * Hp p ^ 2) + H 1) →
        ∀ q : ℝ, OMA.S_arxiv_2001_10447_c2.flowFlux hp hq Hp q 1 =
          (h q 1 - H 1) ^ 2 +
            2 * (OMA.S_arxiv_2001_10447_c2.flowForce (h q) (hp q) (hq q) Ω R -
              OMA.S_arxiv_2001_10447_c2.flowForce H Hp 0 Ω R)) ∧
      (∀ q : ℝ, ∀ p ∈ Ioo 0 1,
        let wp := hp q p - Hp p
        let wq := hq q p
        let wpp := hpp q p - Hpp p
        let wqp := hqp q p
        let wqq := hqq q p
        let Φp := wp ^ 2 / (hp q p * Hp p ^ 2) - wq ^ 2 / hp q p
        let Φq := -wq * ((1 + wq ^ 2) / hp q p ^ 2 - 1 / Hp p ^ 2)
        let Φqq :=
          -((-2 * Hp p * wp + 3 * Hp p ^ 2 * wq ^ 2 - wp ^ 2) / (Hp p ^ 2 * hp q p ^ 2)) * wqq +
            2 * wq * (1 + wq ^ 2) / hp q p ^ 3 * wqp
        let Φqp :=
          -(2 * wq / hp q p) * wqq +
            (2 * Hp p * wp + wp ^ 2 + Hp p ^ 2 * wq ^ 2) / (Hp p ^ 2 * hp q p ^ 2) * wqp
        let Φpp :=
          -(2 * wq / hp q p) * wqp +
            (2 * Hp p * wp + wp ^ 2 + Hp p ^ 2 * wq ^ 2) / (Hp p ^ 2 * hp q p ^ 2) * wpp +
            Hpp p * (-3 * Hp p * wp ^ 2 - 2 * wp ^ 3 + Hp p ^ 3 * wq ^ 2) /
              (Hp p ^ 3 * hp q p ^ 2)
        HasDerivAt (OMA.S_arxiv_2001_10447_c2.flowFlux hp hq Hp q) Φp p ∧
        HasDerivAt (fun q' => OMA.S_arxiv_2001_10447_c2.flowFlux hp hq Hp q' p) Φq q ∧
        HasDerivAt (fun q' => -hq q' p * ((1 + hq q' p ^ 2) / hp q' p ^ 2 - 1 / Hp p ^ 2)) Φqq q ∧
        HasDerivAt (fun p' => -hq q p' * ((1 + hq q p' ^ 2) / hp q p' ^ 2 - 1 / Hp p' ^ 2)) Φqp p ∧
        HasDerivAt (fun p' => (hp q p' - Hp p') ^ 2 / (hp q p' * Hp p' ^ 2) - hq q p' ^ 2 / hp q p') Φpp p ∧
        wp ^ 2 = Hp p ^ 2 * wq ^ 2 + Hp p ^ 2 * hp q p * Φp ∧
        wp * wq = Hp p * hp q p / 2 * (hp q p * Φq - wq * Φp) ∧
        wp ^ 2 = Hp p ^ 2 * hp q p / 2 *
          (Φp + Real.sqrt (Φp ^ 2 + (Φp * wq - Φq * hp q p) ^ 2)) ∧
        (1 + wq ^ 2) / hp q p ^ 2 * Φpp - 2 * (wq / hp q p) * Φqp + Φqq -
          Hpp p * (wp - Hp p) / (Hp p ^ 3 * hp q p) * Φp =
          4 * Hpp p * wp ^ 2 / (Hp p ^ 4 * hp q p ^ 2) ∧
        |b1 q p| ≤ Mb ∧ |b2 q p| ≤ Mb ∧
        (1 + wq ^ 2) / hp q p ^ 2 * Φpp - 2 * (wq / hp q p) * Φqp + Φqq +
          b1 q p * Φq + b2 q p * Φp = 0 ∧
        ((∀ p' ∈ Icc 0 1, Hpp p' = 0) → b1 q p = 0 ∧ b2 q p = 0)) := by
  let ΦpF : ℝ → ℝ → ℝ := fun q p =>
    (hp q p - Hp p) ^ 2 / (hp q p * Hp p ^ 2) - hq q p ^ 2 / hp q p
  let ΦqF : ℝ → ℝ → ℝ := fun q p =>
    -hq q p * ((1 + hq q p ^ 2) / hp q p ^ 2 - 1 / Hp p ^ 2)
  let rF : ℝ → ℝ → ℝ := fun q p =>
    Real.sqrt (ΦpF q p ^ 2 + (ΦpF q p * hq q p - ΦqF q p * hp q p) ^ 2)
  let B1 : ℝ → ℝ → ℝ := fun q p =>
    if rF q p = 0 then 0 else -hp q p * (ΦpF q p * hq q p - ΦqF q p * hp q p) / rF q p
  let B2 : ℝ → ℝ → ℝ := fun q p =>
    if rF q p = 0 then 0 else 1 + (ΦpF q p + hq q p * (ΦpF q p * hq q p - ΦqF q p * hp q p)) / rF q p
  let b1 : ℝ → ℝ → ℝ := fun q p => -2 * Hpp p / (Hp p ^ 2 * hp q p) * B1 q p
  let b2 : ℝ → ℝ → ℝ := fun q p =>
    -(Hpp p * (hp q p - 2 * Hp p) / (Hp p ^ 3 * hp q p) + 2 * Hpp p / (Hp p ^ 2 * hp q p) * B2 q p)
  let Mb : ℝ := 2 * M0 ^ 2 / c0 ^ 3 + 3 * M0 ^ 2 / c0 ^ 4 + 2 * M0 * (2 + M0) / c0 ^ 3
  have hMb_nn : 0 ≤ Mb := by dsimp [Mb]; positivity
  have hΦp_c : ContinuousOn (fun x : ℝ × ℝ => ΦpF x.1 x.2) (univ ×ˢ Icc 0 1) := by
    have hHp2 : ContinuousOn (fun x : ℝ × ℝ => Hp x.2) (univ ×ˢ Icc 0 1) :=
      hHp_c.comp continuousOn_snd (fun x hx => hx.2)
    refine (((hhp_c.sub hHp2).pow 2).div (hhp_c.mul (hHp2.pow 2)) (fun x hx => ?_)).sub
      ((hhq_c.pow 2).div hhp_c (fun x hx => ?_))
    · have hb := hbnd x.1 x.2 hx.2
      exact mul_ne_zero (by linarith) (pow_ne_zero 2 (by linarith))
    · have hb := hbnd x.1 x.2 hx.2; linarith
  refine ⟨b1, b2, Mb, hMb_nn, ?_, ?_, ?_⟩
  · intro q; simp [OMA.S_arxiv_2001_10447_c2.flowFlux]
  · intro Ω R hΩ hbern q
    have hslice : ∀ (f : ℝ → ℝ → ℝ), ContinuousOn (fun x : ℝ × ℝ => f x.1 x.2) (univ ×ˢ Icc 0 1) →
        ContinuousOn (f q) (Icc 0 1) := fun f hf =>
      hf.comp (continuousOn_const.prodMk continuousOn_id) (fun p hp' => ⟨trivial, hp'⟩)
    have hpar := parent_identity (h q) H (hp q) Hp (hq q) Ω R
      (hslice h hh_c) hH_c (hslice hp hhp_c) hHp_c (hslice hq hhq_c) hΩ
      (fun p hp' => (hder q p hp').1) (fun p hp' => (hder q p hp').2.1)
      (fun p hp' => ⟨by linarith [(hbnd q p hp').1], by linarith [(hbnd q p hp').2.2.1]⟩)
      hbern (hbot q).1 hH0
    unfold OMA.S_arxiv_2001_10447_c2.flowFlux
    linarith
  · intro q p hp'
    have hpm : p ∈ Icc 0 1 := Ioo_subset_Icc_self hp'
    have hb := hbnd q p hpm
    have hhp_pos : 0 < hp q p := by linarith [hb.1]
    have hHp_pos : 0 < Hp p := by linarith [hb.2.2.1]
    have hhp0 : hp q p ≠ 0 := hhp_pos.ne'
    have hHp0 : Hp p ≠ 0 := hHp_pos.ne'
    have hd := hder q p hp'
    have hp_eq := hpde q p hp'
    -- 1. HasDerivAt in p of flowFlux
    have hslice : ∀ (f : ℝ → ℝ → ℝ), ContinuousOn (fun x : ℝ × ℝ => f x.1 x.2) (univ ×ˢ Icc 0 1) →
        ContinuousOn (f q) (Icc 0 1) := fun f hf =>
      hf.comp (continuousOn_const.prodMk continuousOn_id) (fun x hx => ⟨trivial, hx⟩)
    have hΦp_slice_c : ContinuousOn (ΦpF q) (Icc 0 1) := by
      have hps := hslice hp hhp_c
      have hqs := hslice hq hhq_c
      refine (((hps.sub hHp_c).pow 2).div (hps.mul (hHp_c.pow 2)) (fun x hx => ?_)).sub
        ((hqs.pow 2).div hps (fun x hx => ?_))
      · have hb' := hbnd q x hx; exact mul_ne_zero (by linarith) (pow_ne_zero 2 (by linarith))
      · have hb' := hbnd q x hx; linarith
    have hdΦp : HasDerivAt (OMA.S_arxiv_2001_10447_c2.flowFlux hp hq Hp q) (ΦpF q p) p := by
      unfold OMA.S_arxiv_2001_10447_c2.flowFlux
      have hmeas : StronglyMeasurableAtFilter (ΦpF q) (𝓝 p) MeasureTheory.volume :=
        ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hΦp_slice_c.mono Ioo_subset_Icc_self) p hp'
      have hint : IntervalIntegrable (ΦpF q) MeasureTheory.volume 0 p :=
        (hΦp_slice_c.mono (Icc_subset_Icc_right hp'.2.le)).intervalIntegrable_of_Icc hp'.1.le
      exact intervalIntegral.integral_hasDerivAt_right hint hmeas
        (hΦp_slice_c.continuousAt (Icc_mem_nhds hp'.1 hp'.2))
    -- Helper: partial derivatives of ΦpF in q and ΦqF in p coincide!
    let ΦqpF : ℝ → ℝ → ℝ := fun q' p' =>
      -(2 * hq q' p' / hp q' p') * hqq q' p' +
        (2 * Hp p' * (hp q' p' - Hp p') + (hp q' p' - Hp p') ^ 2 + Hp p' ^ 2 * hq q' p' ^ 2) /
          (Hp p' ^ 2 * hp q' p' ^ 2) * hqp q' p'
    have hdΦp_q : ∀ q' : ℝ, ∀ p' ∈ Ioo 0 1, HasDerivAt (fun x => ΦpF x p') (ΦqpF q' p') q' := by
      intro q' p' hp''
      have hb' := hbnd q' p' (Ioo_subset_Icc_self hp'')
      have hp0' : hp q' p' ≠ 0 := by linarith [hb'.1]
      have Hp0' : Hp p' ≠ 0 := by linarith [hb'.2.2.1]
      have hd' := hder q' p' hp''
      have hw_q : HasDerivAt (fun x => hp x p' - Hp p') (hqp q' p') q' :=
        (hd'.2.2.2.1.sub (hasDerivAt_const q' (Hp p'))).congr_deriv (sub_zero _)
      have ht1 := (hw_q.pow 2).div (hd'.2.2.2.1.mul (hasDerivAt_const q' (Hp p' ^ 2)))
        (mul_ne_zero hp0' (pow_ne_zero 2 Hp0'))
      have ht2 := (hd'.2.2.2.2.2.1.pow 2).div hd'.2.2.2.1 hp0'
      refine (ht1.sub ht2).congr_deriv ?_
      dsimp [ΦqpF]; field_simp [hp0', Hp0']; ring
    -- 2. HasDerivAt in q of flowFlux via dominated convergence + FTC
    have hdΦq : HasDerivAt (fun q' => OMA.S_arxiv_2001_10447_c2.flowFlux hp hq Hp q' p) (ΦqF q p) q := by
      have hK_comp : IsCompact (Icc (q - 1) (q + 1) ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
      have hΦqp_c : ContinuousOn (fun x : ℝ × ℝ => ΦqpF x.1 x.2) (univ ×ˢ Icc 0 1) := by
        have hHpx : ContinuousOn (fun x : ℝ × ℝ => Hp x.2) (univ ×ˢ Icc 0 1) :=
          hHp_c.comp continuousOn_snd (fun x hx => hx.2)
        refine (((continuousOn_const.mul hhq_c).div hhp_c (fun x hx => by linarith [(hbnd x.1 x.2 hx.2).1])).neg.mul hhqq_c).add
          (((((continuousOn_const.mul hHpx).mul (hhp_c.sub hHpx)).add ((hhp_c.sub hHpx).pow 2)).add
            ((hHpx.pow 2).mul (hhq_c.pow 2))).div ((hHpx.pow 2).mul (hhp_c.pow 2))
              (fun x hx => mul_ne_zero (pow_ne_zero 2 (by linarith [(hbnd x.1 x.2 hx.2).2.2.1]))
                (pow_ne_zero 2 (by linarith [(hbnd x.1 x.2 hx.2).1]))) |>.mul hhqp_c)
      obtain ⟨B, hB⟩ := hK_comp.exists_bound_of_continuousOn
        (hΦqp_c.mono (prod_mono (subset_univ _) Subset.rfl))
      have hle_int : ∫ p' in (0 : ℝ)..p, ΦpF q p' =
          ∫ p' in Ioc (0 : ℝ) p, ΦpF q p' := intervalIntegral.integral_of_le hp'.1.le
      have hfun_eq : (fun q' => OMA.S_arxiv_2001_10447_c2.flowFlux hp hq Hp q' p) =
          fun q' => ∫ p' in Ioc (0 : ℝ) p, ΦpF q' p' := by
        ext q'; unfold OMA.S_arxiv_2001_10447_c2.flowFlux
        exact intervalIntegral.integral_of_le hp'.1.le
      rw [hfun_eq]
      have hs_mem : Icc (q - 1) (q + 1) ∈ 𝓝 q := Icc_mem_nhds (by linarith) (by linarith)
      have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := MeasureTheory.volume.restrict (Ioc 0 p))
        (F := fun q' p' => ΦpF q' p') (F' := fun q' p' => ΦqpF q' p') (x₀ := q)
        (s := Icc (q - 1) (q + 1)) (bound := fun _ => max B 0) hs_mem
        (Eventually.of_forall fun q' =>
          ((hΦp_c.comp (continuousOn_const.prodMk continuousOn_id) (fun x hx => ⟨trivial, hx⟩)).mono
            (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hp'.2.le))).aestronglyMeasurable measurableSet_Ioc)
        (((hΦp_c.comp (continuousOn_const.prodMk continuousOn_id) (fun x hx => ⟨trivial, hx⟩)).mono
          (Icc_subset_Icc_right hp'.2.le)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (((hΦqp_c.comp (continuousOn_const.prodMk continuousOn_id) (fun x hx => ⟨trivial, hx⟩)).mono
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hp'.2.le))).aestronglyMeasurable measurableSet_Ioc)
        (by
          filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with p' hp'' q' hq'
          have hmem : (q', p') ∈ Icc (q - 1) (q + 1) ×ˢ Icc (0 : ℝ) 1 :=
            ⟨hq', hp''.1.le, hp''.2.trans hp'.2.le⟩
          exact (hB (q', p') hmem).trans (le_max_left _ _))
        (MeasureTheory.integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (by
          filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with p' hp'' q' _
          exact hdΦp_q q' p' ⟨hp''.1, lt_of_le_of_lt hp''.2 hp'.2⟩)
      -- Now evaluate ∫_0^p ΦqpF q p' dp' = ΦqF q p - ΦqF q 0 = ΦqF q p via FTC!
      have hdΦq_p : ∀ p' ∈ Ioo 0 1, HasDerivAt (ΦqF q) (ΦqpF q p') p' := by
        intro p' hp''
        have hb' := hbnd q p' (Ioo_subset_Icc_self hp'')
        have hp0' : hp q p' ≠ 0 := by linarith [hb'.1]
        have Hp0' : Hp p' ≠ 0 := by linarith [hb'.2.2.1]
        have hd' := hder q p' hp''
        have h1 := ((hasDerivAt_const p' (1 : ℝ)).add (hd'.2.2.2.2.1.pow 2)).div
          (hd'.2.2.1.pow 2) (pow_ne_zero 2 hp0')
        have h2 := (hasDerivAt_const p' (1 : ℝ)).div (hd'.2.2.2.2.2.2.pow 2) (pow_ne_zero 2 Hp0')
        refine (hd'.2.2.2.2.1.neg.mul (h1.sub h2)).congr_deriv ?_
        have hpd' := congrArg (fun z => 2 * (hq q p' / hp q p') * z) (hpde q p' hp'')
        dsimp [ΦqpF]
        simp only [Pi.sub_apply, Pi.add_apply, Pi.div_apply, Pi.pow_apply, Pi.neg_apply,
          Nat.cast_ofNat, Nat.reduceSub, pow_one]
        field_simp [hp0', Hp0'] at hpd' ⊢
        linear_combination 2 * hpd'
      have hΦq_c : ContinuousOn (ΦqF q) (Icc 0 p) := by
        have hps : ContinuousOn (hp q) (Icc 0 p) :=
          (hhp_c.comp (continuousOn_const.prodMk continuousOn_id) (fun x hx => ⟨trivial, hx⟩)).mono (Icc_subset_Icc_right hp'.2.le)
        have hqs : ContinuousOn (hq q) (Icc 0 p) :=
          (hhq_c.comp (continuousOn_const.prodMk continuousOn_id) (fun x hx => ⟨trivial, hx⟩)).mono (Icc_subset_Icc_right hp'.2.le)
        have hHps : ContinuousOn Hp (Icc 0 p) := hHp_c.mono (Icc_subset_Icc_right hp'.2.le)
        refine hqs.neg.mul (((continuousOn_const.add (hqs.pow 2)).div (hps.pow 2)
          (fun x hx => pow_ne_zero 2 (by linarith [(hbnd q x ⟨hx.1, hx.2.trans hp'.2.le⟩).1]))).sub
          (continuousOn_const.div (hHps.pow 2)
            (fun x hx => pow_ne_zero 2 (by linarith [(hbnd q x ⟨hx.1, hx.2.trans hp'.2.le⟩).2.2.1]))))
      have hftc_q : ∫ p' in (0 : ℝ)..p, ΦqpF q p' = ΦqF q p - ΦqF q 0 := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hp'.1.le hΦq_c
          (fun p' hp'' => hdΦq_p p' ⟨hp''.1, hp''.2.trans hp'.2⟩) ?_
        exact ((hΦqp_c.comp (continuousOn_const.prodMk continuousOn_id) (fun x hx => ⟨trivial, hx⟩)).mono
          (Icc_subset_Icc_right hp'.2.le)).intervalIntegrable_of_Icc hp'.1.le
      have hΦq0 : ΦqF q 0 = 0 := by dsimp [ΦqF]; rw [(hbot q).2]; ring
      rw [← intervalIntegral.integral_of_le hp'.1.le, hftc_q, hΦq0, sub_zero] at hdom
      exact hdom.2
    -- 3. Second derivatives Φqq, Φqp, Φpp
    have hdΦqq : HasDerivAt (fun q' => ΦqF q' p)
        (-((-2 * Hp p * (hp q p - Hp p) + 3 * Hp p ^ 2 * hq q p ^ 2 - (hp q p - Hp p) ^ 2) /
          (Hp p ^ 2 * hp q p ^ 2)) * hqq q p +
          2 * hq q p * (1 + hq q p ^ 2) / hp q p ^ 3 * hqp q p) q := by
      have h1 := ((hasDerivAt_const q (1 : ℝ)).add (hd.2.2.2.2.2.1.pow 2)).div
        (hd.2.2.2.1.pow 2) (pow_ne_zero 2 hhp0)
      have h2 := hasDerivAt_const q (1 / Hp p ^ 2)
      refine (hd.2.2.2.2.2.1.neg.mul (h1.sub h2)).congr_deriv ?_
      simp only [Pi.sub_apply, Pi.add_apply, Pi.div_apply, Pi.pow_apply, Pi.neg_apply,
        Nat.cast_ofNat, Nat.reduceSub, pow_one]
      field_simp [hhp0, hHp0]; ring
    have hdΦqp : HasDerivAt (ΦqF q) (ΦqpF q p) p := by
      have h1 := ((hasDerivAt_const p (1 : ℝ)).add (hd.2.2.2.2.1.pow 2)).div
        (hd.2.2.1.pow 2) (pow_ne_zero 2 hhp0)
      have h2 := (hasDerivAt_const p (1 : ℝ)).div (hd.2.2.2.2.2.2.pow 2) (pow_ne_zero 2 hHp0)
      refine (hd.2.2.2.2.1.neg.mul (h1.sub h2)).congr_deriv ?_
      have hpd' := congrArg (fun z => 2 * (hq q p / hp q p) * z) hp_eq
      dsimp [ΦqpF]
      simp only [Pi.sub_apply, Pi.add_apply, Pi.div_apply, Pi.pow_apply, Pi.neg_apply,
        Nat.cast_ofNat, Nat.reduceSub, pow_one]
      field_simp [hhp0, hHp0] at hpd' ⊢
      linear_combination 2 * hpd'
    have hdΦpp : HasDerivAt (ΦpF q)
        (-(2 * hq q p / hp q p) * hqp q p +
          (2 * Hp p * (hp q p - Hp p) + (hp q p - Hp p) ^ 2 + Hp p ^ 2 * hq q p ^ 2) /
            (Hp p ^ 2 * hp q p ^ 2) * (hpp q p - Hpp p) +
          Hpp p * (-3 * Hp p * (hp q p - Hp p) ^ 2 - 2 * (hp q p - Hp p) ^ 3 + Hp p ^ 3 * hq q p ^ 2) /
            (Hp p ^ 3 * hp q p ^ 2)) p := by
      have hw_p : HasDerivAt (fun x => hp q x - Hp x) (hpp q p - Hpp p) p :=
        hd.2.2.1.sub hd.2.2.2.2.2.2
      have ht1 := (hw_p.pow 2).div (hd.2.2.1.mul (hd.2.2.2.2.2.2.pow 2))
        (mul_ne_zero hhp0 (pow_ne_zero 2 hHp0))
      have ht2 := (hd.2.2.2.2.1.pow 2).div hd.2.2.1 hhp0
      refine (ht1.sub ht2).congr_deriv ?_
      simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply,
        Nat.cast_ofNat, Nat.reduceSub, pow_one]
      field_simp [hhp0, hHp0]; ring
    -- 4. Algebraic identities: killwp, wpwq, wp2, inhom, bounds, hom, irrotational
    have hkill : (hp q p - Hp p) ^ 2 = Hp p ^ 2 * hq q p ^ 2 + Hp p ^ 2 * hp q p * ΦpF q p := by
      dsimp [ΦpF]; field_simp [hhp0, hHp0]; ring
    have hwpwq : (hp q p - Hp p) * hq q p = Hp p * hp q p / 2 * (hp q p * ΦqF q p - hq q p * ΦpF q p) := by
      dsimp [ΦpF, ΦqF]; field_simp [hhp0, hHp0]; ring
    have hwp2 : (hp q p - Hp p) ^ 2 = Hp p ^ 2 * hp q p / 2 * (ΦpF q p + rF q p) := by
      have hsq_eq : (2 * (hp q p - Hp p) ^ 2 - Hp p ^ 2 * hp q p * ΦpF q p) ^ 2 =
          (Hp p ^ 2 * hp q p * rF q p) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        dsimp [ΦpF, ΦqF]; field_simp [hhp0, hHp0]; ring
      have hnn : 0 ≤ 2 * (hp q p - Hp p) ^ 2 - Hp p ^ 2 * hp q p * ΦpF q p := by
        have : 2 * (hp q p - Hp p) ^ 2 - Hp p ^ 2 * hp q p * ΦpF q p =
            (hp q p - Hp p) ^ 2 + Hp p ^ 2 * hq q p ^ 2 := by linear_combination hkill
        rw [this]; positivity
      have hr_nn : 0 ≤ Hp p ^ 2 * hp q p * rF q p := by dsimp [rF]; positivity
      have heq_root : 2 * (hp q p - Hp p) ^ 2 - Hp p ^ 2 * hp q p * ΦpF q p =
          Hp p ^ 2 * hp q p * rF q p := by
        have h1 := sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq
        rcases h1 with h1 | h1
        · exact h1
        · linarith
      linarith
    have hinhom : (1 + hq q p ^ 2) / hp q p ^ 2 *
        (-(2 * hq q p / hp q p) * hqp q p +
          (2 * Hp p * (hp q p - Hp p) + (hp q p - Hp p) ^ 2 + Hp p ^ 2 * hq q p ^ 2) /
            (Hp p ^ 2 * hp q p ^ 2) * (hpp q p - Hpp p) +
          Hpp p * (-3 * Hp p * (hp q p - Hp p) ^ 2 - 2 * (hp q p - Hp p) ^ 3 + Hp p ^ 3 * hq q p ^ 2) /
            (Hp p ^ 3 * hp q p ^ 2)) -
        2 * (hq q p / hp q p) * ΦqpF q p +
        (-((-2 * Hp p * (hp q p - Hp p) + 3 * Hp p ^ 2 * hq q p ^ 2 - (hp q p - Hp p) ^ 2) /
          (Hp p ^ 2 * hp q p ^ 2)) * hqq q p +
          2 * hq q p * (1 + hq q p ^ 2) / hp q p ^ 3 * hqp q p) -
        Hpp p * ((hp q p - Hp p) - Hp p) / (Hp p ^ 3 * hp q p) * ΦpF q p =
        4 * Hpp p * (hp q p - Hp p) ^ 2 / (Hp p ^ 4 * hp q p ^ 2) := by
      have hkey := congrArg (fun z =>
        (2 * Hp p * (hp q p - Hp p) + (hp q p - Hp p) ^ 2 + Hp p ^ 2 * hq q p ^ 2) /
          (Hp p ^ 2 * hp q p ^ 2) * z) hp_eq
      dsimp [ΦpF, ΦqpF]
      field_simp [hhp0, hHp0] at hkey ⊢
      linear_combination hkey
    obtain ⟨hb1_bd, hb2_bd, hhom⟩ := prop_ffff_bounds_and_hom
      (hp q p) (hq q p) (Hp p) (Hpp p) (hp q p - Hp p) (ΦpF q p) (ΦqF q p) c0 M0
      hc0 hM0 rfl hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2 hwp2 _ hinhom
    have hirrot : (∀ p' ∈ Icc 0 1, Hpp p' = 0) → b1 q p = 0 ∧ b2 q p = 0 := fun h0 => by
      have hp0 := h0 p hpm
      simp [b1, b2, hp0]
    exact ⟨hdΦp, hdΦq, hdΦqq, hdΦqp, hdΦpp, hkill, hwpwq, hwp2, hinhom, hb1_bd, hb2_bd, hhom, hirrot⟩

/-- Conjunct 3: Solitary-wave weak maximum principle on the strip `R × [0, 1]`. -/
private lemma strip_max_principle
    (Φ Φq Φp Φqq Φqp Φpq Φpp hp hq b1 b2 : ℝ → ℝ → ℝ) (c0 M0 Mb : ℝ)
    (hc0 : 0 < c0) (hM0 : 0 < M0) (hMb : 0 ≤ Mb)
    (hΦ_c : ContinuousOn (fun x : ℝ × ℝ => Φ x.1 x.2) (univ ×ˢ Icc 0 1))
    (hint : ∀ q : ℝ, ∀ p ∈ Ioo 0 1,
      HasFDerivAt (fun x : ℝ × ℝ => Φ x.1 x.2)
        (Φq q p • ContinuousLinearMap.fst ℝ ℝ ℝ + Φp q p • ContinuousLinearMap.snd ℝ ℝ ℝ) (q, p) ∧
      HasFDerivAt (fun x : ℝ × ℝ => Φq x.1 x.2)
        (Φqq q p • ContinuousLinearMap.fst ℝ ℝ ℝ + Φqp q p • ContinuousLinearMap.snd ℝ ℝ ℝ) (q, p) ∧
      HasFDerivAt (fun x : ℝ × ℝ => Φp x.1 x.2)
        (Φpq q p • ContinuousLinearMap.fst ℝ ℝ ℝ + Φpp q p • ContinuousLinearMap.snd ℝ ℝ ℝ) (q, p) ∧
      Φqp q p = Φpq q p ∧
      c0 ≤ hp q p ∧ hp q p ≤ M0 ∧ |b2 q p| ≤ Mb ∧
      (1 + hq q p ^ 2) / hp q p ^ 2 * Φpp q p - 2 * (hq q p / hp q p) * Φqp q p + Φqq q p +
        b1 q p * Φq q p + b2 q p * Φp q p = 0)
    (hbc : ∀ q : ℝ, Φ q 0 = 0 ∧ 0 ≤ Φ q 1)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ Q : ℝ, 0 ≤ Q ∧ ∀ q : ℝ, Q ≤ |q| → ∀ p ∈ Icc 0 1, -ε ≤ Φ q p) :
    ∀ q : ℝ, ∀ p ∈ Icc 0 1, 0 ≤ Φ q p := by
  intro q_star p_star hp_star
  by_contra hneg
  push Not at hneg
  let α : ℝ := (Mb + 1) * M0 ^ 2
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have heα_pos : 0 < Real.exp α := Real.exp_pos α
  let ε : ℝ := (-Φ q_star p_star) / (4 * Real.exp α)
  have hε_pos : 0 < ε := div_pos (by linarith) (by positivity)
  obtain ⟨Q0, hQ0_nn, hQ0⟩ := hdec (ε * Real.exp α / 2) (by positivity)
  let Q : ℝ := max Q0 (|q_star| + 1)
  have hQ_pos : 0 < Q := by
    have : |q_star| + 1 ≤ Q := le_max_right _ _
    linarith [abs_nonneg q_star]
  let Ψ : ℝ × ℝ → ℝ := fun x => Φ x.1 x.2 + ε * (2 * Real.exp α - Real.exp (α * x.2))
  have hΨ_c : ContinuousOn Ψ (Icc (-Q) Q ×ˢ Icc (0 : ℝ) 1) := by
    refine (hΦ_c.mono (prod_mono (subset_univ _) Subset.rfl)).add ?_
    exact (continuousOn_const.mul (continuousOn_const.sub
      (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).continuousOn))
  have hcomp : IsCompact (Icc (-Q) Q ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hne : (Icc (-Q) Q ×ˢ Icc (0 : ℝ) 1).Nonempty := ⟨(0, 0), ⟨by linarith, by linarith⟩, by norm_num, by norm_num⟩
  obtain ⟨⟨q0, p0⟩, hmem, hmin⟩ := hcomp.exists_isMinOn hne hΨ_c
  have hΨ_star_neg : Ψ (q_star, p_star) < 0 := by
    have hle_e : Real.exp α ≤ 2 * Real.exp α - Real.exp (α * p_star) := by
      have : Real.exp (α * p_star) ≤ Real.exp α :=
        Real.exp_le_exp.mpr (by nlinarith [hp_star.2])
      linarith
    have hge_0 : 0 < Real.exp (α * p_star) := Real.exp_pos _
    have hval : ε * (2 * Real.exp α - Real.exp (α * p_star)) ≤ -Φ q_star p_star / 2 := by
      dsimp [ε]; field_simp [heα_pos.ne']; nlinarith
    dsimp [Ψ]; linarith
  have hstar_mem : (q_star, p_star) ∈ Icc (-Q) Q ×ˢ Icc (0 : ℝ) 1 := by
    have hq_le : |q_star| ≤ Q := by
      have : |q_star| + 1 ≤ Q := le_max_right _ _
      linarith
    exact ⟨abs_le.mp hq_le, hp_star⟩
  have hΨ_neg : Ψ (q0, p0) < 0 := lt_of_le_of_lt (hmin hstar_mem) hΨ_star_neg
  -- Rule out boundary: p0 ≠ 0, p0 ≠ 1, |q0| < Q
  have hp0_pos : 0 < p0 := by
    refine lt_of_le_of_ne hmem.2.1 (fun h0 => ?_)
    have : 0 < Ψ (q0, p0) := by
      dsimp [Ψ]; rw [← h0, (hbc q0).1, mul_zero, Real.exp_zero]
      have : 1 < Real.exp α := Real.one_lt_exp_iff.mpr hα_pos
      nlinarith
    linarith
  have hp0_lt : p0 < 1 := by
    refine lt_of_le_of_ne hmem.2.2 (fun h1 => ?_)
    have : 0 < Ψ (q0, p0) := by
      dsimp [Ψ]; rw [h1, mul_one]; linarith [(hbc q0).2, mul_pos hε_pos heα_pos]
    linarith
  have hq0_gt : -Q < q0 := by
    refine lt_of_le_of_ne hmem.1.1 (fun h => ?_)
    have hge : Q0 ≤ |q0| := by
      rw [← h, abs_neg, abs_of_pos hQ_pos]; exact le_max_left _ _
    have hΦge := hQ0 q0 hge p0 hmem.2
    have hexp_le : Real.exp (α * p0) ≤ Real.exp α :=
      Real.exp_le_exp.mpr (by nlinarith [hmem.2.2])
    have : 0 < Ψ (q0, p0) := by dsimp [Ψ]; nlinarith
    linarith
  have hq0_lt : q0 < Q := by
    refine lt_of_le_of_ne hmem.1.2 (fun h => ?_)
    have hge : Q0 ≤ |q0| := by
      rw [h, abs_of_pos hQ_pos]; exact le_max_left _ _
    have hΦge := hQ0 q0 hge p0 hmem.2
    have hexp_le : Real.exp (α * p0) ≤ Real.exp α :=
      Real.exp_le_exp.mpr (by nlinarith [hmem.2.2])
    have : 0 < Ψ (q0, p0) := by dsimp [Ψ]; nlinarith
    linarith
  -- (q0, p0) is an interior local minimum!
  have hloc : IsLocalMin Ψ (q0, p0) := by
    have hopen : Ioo (-Q) Q ×ˢ Ioo (0 : ℝ) 1 ∈ 𝓝 (q0, p0) :=
      (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨⟨hq0_gt, hq0_lt⟩, ⟨hp0_pos, hp0_lt⟩⟩
    exact Filter.eventually_of_mem hopen (fun x hx =>
      hmin ⟨Ioo_subset_Icc_self hx.1, Ioo_subset_Icc_self hx.2⟩)
  -- Directional derivative helper
  have hdir : ∀ v1 v2 : ℝ,
      let g : ℝ → ℝ := fun t => Ψ (q0 + t * v1, p0 + t * v2)
      let g' : ℝ → ℝ := fun t =>
        v1 * Φq (q0 + t * v1) (p0 + t * v2) +
        v2 * (Φp (q0 + t * v1) (p0 + t * v2) - ε * α * Real.exp (α * (p0 + t * v2)))
      g' 0 = 0 ∧
      0 ≤ v1 ^ 2 * Φqq q0 p0 + 2 * v1 * v2 * Φqp q0 p0 +
        v2 ^ 2 * (Φpp q0 p0 - ε * α ^ 2 * Real.exp (α * p0)) := by
    intro v1 v2 g g'
    let γ : ℝ → ℝ × ℝ := fun t => (q0 + t * v1, p0 + t * v2)
    have hγ_c : Continuous γ := (continuous_const.add (continuous_id.mul continuous_const)).prodMk
      (continuous_const.add (continuous_id.mul continuous_const))
    have hγ_d : ∀ t : ℝ, HasDerivAt γ (v1, v2) t := fun t =>
      ((hasDerivAt_const t q0).add ((hasDerivAt_id t).mul_const v1)).prodMk
        ((hasDerivAt_const t p0).add ((hasDerivAt_id t).mul_const v2)) |>.congr_deriv (by simp)
    have hγ0 : γ 0 = (q0, p0) := by simp [γ]
    have hg_min : IsLocalMin g 0 := by
      have : ∀ᶠ x in 𝓝 (γ 0), Ψ (γ 0) ≤ Ψ x := by rwa [hγ0]
      exact (hγ_c.continuousAt.eventually this).mono (fun t ht => by simpa [g, γ] using ht)
    have hnhds : ∀ᶠ t in 𝓝 (0 : ℝ), p0 + t * v2 ∈ Ioo (0 : ℝ) 1 := by
      have : ∀ᶠ x in 𝓝 (γ 0), x.2 ∈ Ioo (0 : ℝ) 1 := by
        rw [hγ0]; exact (isOpen_Ioo.preimage continuous_snd).mem_nhds ⟨hp0_pos, hp0_lt⟩
      exact hγ_c.continuousAt.eventually this
    have h1_ev : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt g (g' t) t := by
      filter_upwards [hnhds] with t ht
      have hfd := (hint (q0 + t * v1) (p0 + t * v2) ht).1
      have hΦ_d := hfd.comp_hasDerivAt t (hγ_d t)
      have hbar_d : HasDerivAt (fun s => ε * (2 * Real.exp α - Real.exp (α * (p0 + s * v2))))
          (-ε * α * v2 * Real.exp (α * (p0 + t * v2))) t := by
        have hin : HasDerivAt (fun s => α * (p0 + s * v2)) (α * v2) t := by
          simpa using ((hasDerivAt_const t p0).add ((hasDerivAt_id t).mul_const v2)).const_mul α
        have he := Real.hasDerivAt_exp _ |>.comp t hin
        exact ((hasDerivAt_const t (2 * Real.exp α)).sub he).const_mul ε |>.congr_deriv (by ring)
      exact (hΦ_d.add hbar_d).congr_deriv (by
        simp [g', ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]; ring)
    have h2 : HasDerivAt g' (v1 ^ 2 * Φqq q0 p0 + 2 * v1 * v2 * Φqp q0 p0 +
        v2 ^ 2 * (Φpp q0 p0 - ε * α ^ 2 * Real.exp (α * p0))) 0 := by
      have hi := hint q0 p0 ⟨hp0_pos, hp0_lt⟩
      have hfq : HasFDerivAt (fun x : ℝ × ℝ => Φq x.1 x.2)
          (Φqq q0 p0 • ContinuousLinearMap.fst ℝ ℝ ℝ + Φqp q0 p0 • ContinuousLinearMap.snd ℝ ℝ ℝ) (γ 0) := by
        rw [hγ0]; exact hi.2.1
      have hfp : HasFDerivAt (fun x : ℝ × ℝ => Φp x.1 x.2)
          (Φpq q0 p0 • ContinuousLinearMap.fst ℝ ℝ ℝ + Φpp q0 p0 • ContinuousLinearMap.snd ℝ ℝ ℝ) (γ 0) := by
        rw [hγ0]; exact hi.2.2.1
      have hdq : HasDerivAt (fun t => Φq (γ t).1 (γ t).2) (v1 * Φqq q0 p0 + v2 * Φqp q0 p0) 0 :=
        (hfq.comp_hasDerivAt 0 (hγ_d 0)).congr_deriv (by
          simp [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]; ring)
      have hdp : HasDerivAt (fun t => Φp (γ t).1 (γ t).2) (v1 * Φpq q0 p0 + v2 * Φpp q0 p0) 0 :=
        (hfp.comp_hasDerivAt 0 (hγ_d 0)).congr_deriv (by
          simp [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]; ring)
      have hbar2 : HasDerivAt (fun t => ε * α * Real.exp (α * (p0 + t * v2)))
          (ε * α ^ 2 * v2 * Real.exp (α * p0)) 0 := by
        have hin : HasDerivAt (fun s => α * (p0 + s * v2)) (α * v2) 0 := by
          simpa using ((hasDerivAt_const (0 : ℝ) p0).add ((hasDerivAt_id 0).mul_const v2)).const_mul α
        have he := Real.hasDerivAt_exp _ |>.comp 0 hin
        exact (he.const_mul (ε * α)).congr_deriv (by simp; ring)
      have hcomb := (hdq.const_mul v1).add ((hdp.sub hbar2).const_mul v2)
      refine hcomb.congr_deriv ?_
      rw [← hi.2.2.2.1]; ring
    exact ⟨hg_min.hasDerivAt_eq_zero h1_ev.self_of_nhds,
      second_deriv_nonneg_of_isLocalMin hg_min h1_ev h2⟩
  have h01 := hdir 0 1
  have h10 := hdir 1 0
  have hΦq0 : Φq q0 p0 = 0 := by simpa using h10.1
  have hΦp0 : Φp q0 p0 = ε * α * Real.exp (α * p0) := by
    have := h01.1; simp at this; linarith
  have hi := hint q0 p0 ⟨hp0_pos, hp0_lt⟩
  have hhp0_pos : 0 < hp q0 p0 := by linarith [hi.2.2.2.2.1]
  have hv1 := (hdir 0 (1 / hp q0 p0)).2
  have hv2 := (hdir 1 (-hq q0 p0 / hp q0 p0)).2
  have hsum_nn : 0 ≤ (1 + hq q0 p0 ^ 2) / hp q0 p0 ^ 2 * (Φpp q0 p0 - ε * α ^ 2 * Real.exp (α * p0)) -
      2 * (hq q0 p0 / hp q0 p0) * Φqp q0 p0 + Φqq q0 p0 := by
    have hadd := add_nonneg hv1 hv2
    have hrew :
        (0 ^ 2 * Φqq q0 p0 + 2 * 0 * (1 / hp q0 p0) * Φqp q0 p0 +
          (1 / hp q0 p0) ^ 2 * (Φpp q0 p0 - ε * α ^ 2 * Real.exp (α * p0))) +
        (1 ^ 2 * Φqq q0 p0 + 2 * 1 * (-hq q0 p0 / hp q0 p0) * Φqp q0 p0 +
          (-hq q0 p0 / hp q0 p0) ^ 2 * (Φpp q0 p0 - ε * α ^ 2 * Real.exp (α * p0))) =
        (1 + hq q0 p0 ^ 2) / hp q0 p0 ^ 2 * (Φpp q0 p0 - ε * α ^ 2 * Real.exp (α * p0)) -
          2 * (hq q0 p0 / hp q0 p0) * Φqp q0 p0 + Φqq q0 p0 := by
      field_simp [hhp0_pos.ne']; ring
    linarith
  have hpde0 := hi.2.2.2.2.2.2.2
  rw [hΦq0, hΦp0, mul_zero, add_zero] at hpde0
  have ha_ge : 1 / M0 ^ 2 ≤ (1 + hq q0 p0 ^ 2) / hp q0 p0 ^ 2 := by
    have h1 : (1 : ℝ) ≤ 1 + hq q0 p0 ^ 2 := by nlinarith
    have h2 : hp q0 p0 ^ 2 ≤ M0 ^ 2 := by nlinarith [hi.2.2.2.2.2.1]
    exact div_le_div₀ (by positivity) h1 (pow_pos hhp0_pos 2) h2
  have hb2_ge : -Mb ≤ b2 q0 p0 := (abs_le.mp hi.2.2.2.2.2.2.1).1
  have hcoef_pos : 0 < (1 + hq q0 p0 ^ 2) / hp q0 p0 ^ 2 * α + b2 q0 p0 := by
    have : Mb + 1 ≤ (1 + hq q0 p0 ^ 2) / hp q0 p0 ^ 2 * α := by
      calc Mb + 1 = 1 / M0 ^ 2 * α := by dsimp [α]; field_simp [hM0.ne']
        _ ≤ (1 + hq q0 p0 ^ 2) / hp q0 p0 ^ 2 * α := mul_le_mul_of_nonneg_right ha_ge hα_pos.le
    linarith
  have hpos_val : 0 < ε * α * Real.exp (α * p0) * ((1 + hq q0 p0 ^ 2) / hp q0 p0 ^ 2 * α + b2 q0 p0) := by
    positivity
  linarith

/-- Conjunct 4: Sturm-Liouville integral identity and sign change. -/
private lemma sl_identity_and_sign_change (Hp φ φp : ℝ → ℝ) (τ : ℝ)
    (hτ : 0 < τ)
    (hHp_c : ContinuousOn Hp (Icc 0 1))
    (hφ_c : ContinuousOn φ (Icc 0 1))
    (hφp_c : ContinuousOn φp (Icc 0 1))
    (hHp_pos : ∀ p ∈ Icc 0 1, 0 < Hp p)
    (hder : ∀ p ∈ Ioo 0 1,
      HasDerivAt φ (φp p) p ∧
      HasDerivAt (fun p' => φp p' / Hp p' ^ 3) (-(τ ^ 2 * φ p / Hp p)) p)
    (hφ0 : φ 0 = 0)
    (hroot : ∃ p1 ∈ Ioo 0 1, φ p1 = 0)
    (hnt : ∃ p2 ∈ Ioo 0 1, φ p2 ≠ 0) :
    (∀ p ∈ Icc 0 1,
      ∫ p' in (0 : ℝ)..p, (φp p' ^ 2 / Hp p' ^ 3 - τ ^ 2 * φ p' ^ 2 / Hp p') =
        φ p * φp p / Hp p ^ 3) ∧
    (∃ p0 ∈ Ioo 0 1, φ p0 * φp p0 < 0) := by
  have hid : ∀ p ∈ Icc 0 1,
      ∫ p' in (0 : ℝ)..p, (φp p' ^ 2 / Hp p' ^ 3 - τ ^ 2 * φ p' ^ 2 / Hp p') =
        φ p * φp p / Hp p ^ 3 := by
    intro p hp
    let F : ℝ → ℝ := fun x => φ x * (φp x / Hp x ^ 3)
    have hF_c : ContinuousOn F (Icc 0 p) :=
      (hφ_c.mono (Icc_subset_Icc_right hp.2)).mul
        ((hφp_c.mono (Icc_subset_Icc_right hp.2)).div
          ((hHp_c.mono (Icc_subset_Icc_right hp.2)).pow 3)
          (fun x hx => pow_ne_zero 3 (hHp_pos x ⟨hx.1, hx.2.trans hp.2⟩).ne'))
    have hF_d : ∀ x ∈ Ioo 0 p, HasDerivAt F (φp x ^ 2 / Hp x ^ 3 - τ ^ 2 * φ x ^ 2 / Hp x) x := by
      intro x hx
      have hd := hder x ⟨hx.1, hx.2.trans_le hp.2⟩
      exact (hd.1.mul hd.2).congr_deriv (by ring)
    have hint_c : ContinuousOn (fun p' => φp p' ^ 2 / Hp p' ^ 3 - τ ^ 2 * φ p' ^ 2 / Hp p') (Icc 0 p) :=
      (((hφp_c.pow 2).div (hHp_c.pow 3) (fun x hx => pow_ne_zero 3 (hHp_pos x hx).ne')).sub
        ((continuousOn_const.mul (hφ_c.pow 2)).div hHp_c (fun x hx => (hHp_pos x hx).ne'))).mono
        (Icc_subset_Icc_right hp.2)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hp.1 hF_c hF_d
      (hint_c.intervalIntegrable_of_Icc hp.1)
    have hF0 : F 0 = 0 := by dsimp [F]; rw [hφ0, zero_mul]
    rw [hF0, sub_zero] at hftc
    rw [hftc]; dsimp [F]; ring
  refine ⟨hid, ?_⟩
  obtain ⟨p1, hp1, hφ1⟩ := hroot
  obtain ⟨p2, hp2, hφ2⟩ := hnt
  -- First show φ is not identically zero on (0, p1) using Gronwall energy uniqueness
  have hnt_left : ∃ x ∈ Ioo 0 p1, φ x ≠ 0 := by
    by_contra hall0
    push Not at hall0
    have hφp1 : φp p1 = 0 := by
      have hsub : ∀ p ∈ Ioo 0 p1, φp p = 0 := fun p hp => by
        have hloc : φ =ᶠ[𝓝 p] fun _ => (0 : ℝ) :=
          Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hp) (fun x hx => hall0 x hx)
        have h0 : HasDerivAt φ 0 p := (hasDerivAt_const p (0 : ℝ)).congr_of_eventuallyEq hloc
        exact (hder p ⟨hp.1, hp.2.trans hp1.2⟩).1.unique h0
      have hlim : Tendsto φp (𝓝[<] p1) (𝓝 (φp p1)) :=
        (hφp_c.continuousAt (Icc_mem_nhds hp1.1 hp1.2)).tendsto.mono_left nhdsWithin_le_nhds
      have hlim0 : Tendsto φp (𝓝[<] p1) (𝓝 0) :=
        tendsto_const_nhds.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsLT hp1.1) (fun x hx => (hsub x hx).symm))
      exact tendsto_nhds_unique hlim hlim0
    have hp2_ge : p1 < p2 := by
      by_contra hle; push Not at hle
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hφ2 (hall0 p2 ⟨hp2.1, hlt⟩)
      · exact hφ2 (heq ▸ hφ1)
    obtain ⟨pmin, hpm_m, hpm_min⟩ := isCompact_Icc.exists_isMinOn
      ⟨0, by norm_num, by norm_num⟩ hHp_c
    obtain ⟨pmax, hpM_m, hpM_max⟩ := isCompact_Icc.exists_isMaxOn
      ⟨0, by norm_num, by norm_num⟩ hHp_c
    let c0 := Hp pmin
    let M0 := Hp pmax
    have hc0 : 0 < c0 := hHp_pos pmin hpm_m
    let K : ℝ := M0 ^ 3 + τ ^ 2 / c0
    have hM0_pos : 0 < M0 := hHp_pos pmax hpM_m
    have hK_nn : 0 ≤ K := by dsimp [K]; positivity
    let E : ℝ → ℝ := fun p => φ p ^ 2 + (φp p / Hp p ^ 3) ^ 2
    let G : ℝ → ℝ := fun p => Real.exp (-K * p) * E p
    have hG_c : ContinuousOn G (Icc p1 p2) := by
      refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul ?_
      exact ((hφ_c.pow 2).add ((hφp_c.div (hHp_c.pow 3)
        (fun x hx => pow_ne_zero 3 (hHp_pos x hx).ne')).pow 2)).mono
        (Icc_subset_Icc hp1.1.le hp2.2.le)
    have hG_d : ∀ p ∈ Ioo p1 p2, HasDerivAt G
        (Real.exp (-K * p) * (2 * (Hp p ^ 3 - τ ^ 2 / Hp p) * (φ p * (φp p / Hp p ^ 3)) - K * E p)) p := by
      intro p hp
      have hpm : p ∈ Ioo 0 1 := ⟨hp1.1.trans hp.1, hp.2.trans hp2.2⟩
      have hd := hder p hpm
      have hE_d : HasDerivAt E (2 * (Hp p ^ 3 - τ ^ 2 / Hp p) * (φ p * (φp p / Hp p ^ 3))) p := by
        refine ((hd.1.pow 2).add (hd.2.pow 2)).congr_deriv ?_
        have hHp0 := (hHp_pos p (Ioo_subset_Icc_self hpm)).ne'
        simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
        field_simp [hHp0]; ring
      have hexp_d : HasDerivAt (fun x => Real.exp (-K * x)) (-K * Real.exp (-K * p)) p :=
        ((Real.hasDerivAt_exp (-K * p)).comp p ((hasDerivAt_id p).const_mul (-K))).congr_deriv (by ring)
      exact (hexp_d.mul hE_d).congr_deriv (by ring)
    have hG_nonpos : ∀ p ∈ interior (Icc p1 p2), deriv G p ≤ 0 := by
      intro p hp
      rw [interior_Icc] at hp
      rw [(hG_d p hp).deriv]
      have hpm : p ∈ Icc 0 1 := ⟨hp1.1.le.trans hp.1.le, hp.2.le.trans hp2.2.le⟩
      have hHp_l : c0 ≤ Hp p := hpm_min hpm
      have hHp_u : Hp p ≤ M0 := hpM_max hpm
      have hHp_p : 0 < Hp p := lt_of_lt_of_le hc0 hHp_l
      have hM0_p : 0 < M0 := lt_of_lt_of_le hHp_p hHp_u
      have hcoef : |Hp p ^ 3 - τ ^ 2 / Hp p| ≤ K := by
        have h1 : 0 ≤ Hp p ^ 3 := by positivity
        have h2 : Hp p ^ 3 ≤ M0 ^ 3 := by gcongr
        have h3 : 0 ≤ τ ^ 2 / Hp p := by positivity
        have h4 : τ ^ 2 / Hp p ≤ τ ^ 2 / c0 := by gcongr
        rw [abs_le]; dsimp [K]; constructor <;> linarith
      have h2prod : |2 * (φ p * (φp p / Hp p ^ 3))| ≤ E p := by
        dsimp [E]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul]
        nlinarith [sq_nonneg (|φ p| - |φp p / Hp p ^ 3|), sq_abs (φ p), sq_abs (φp p / Hp p ^ 3)]
      have hbound : 2 * (Hp p ^ 3 - τ ^ 2 / Hp p) * (φ p * (φp p / Hp p ^ 3)) ≤ K * E p := by
        have := (abs_le.mp (show |(Hp p ^ 3 - τ ^ 2 / Hp p) * (2 * (φ p * (φp p / Hp p ^ 3)))| ≤ K * E p by
          rw [abs_mul]; exact mul_le_mul hcoef h2prod (abs_nonneg _) hK_nn)).2
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
    have hanti : AntitoneOn G (Icc p1 p2) :=
      antitoneOn_of_deriv_nonpos (convex_Icc p1 p2) hG_c
        (fun p hp => by rw [interior_Icc] at hp; exact (hG_d p hp).differentiableAt.differentiableWithinAt)
        hG_nonpos
    have hle : G p2 ≤ G p1 := hanti ⟨le_rfl, hp2_ge.le⟩ ⟨hp2_ge.le, le_rfl⟩ hp2_ge.le
    have hG1 : G p1 = 0 := by simp [G, E, hφ1, hφp1]
    rw [hG1] at hle
    have hE2_pos : 0 < E p2 := by dsimp [E]; positivity
    have hG2_pos : 0 < G p2 := mul_pos (Real.exp_pos _) hE2_pos
    linarith
  -- Now maximize φ² on [0, p1] and apply MVT on [p*, p1]
  obtain ⟨x0, hx0, hφx0⟩ := hnt_left
  let g : ℝ → ℝ := fun p => φ p ^ 2
  have hg_c : ContinuousOn g (Icc 0 p1) := (hφ_c.mono (Icc_subset_Icc_right hp1.2.le)).pow 2
  obtain ⟨ps, hps_m, hps_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, by norm_num, hp1.1.le⟩ hg_c
  have hgps_pos : 0 < g ps :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hφx0) (hps_max (Ioo_subset_Icc_self hx0))
  have hps_lt : ps < p1 :=
    lt_of_le_of_ne hps_m.2 (fun he => by rw [he] at hgps_pos; dsimp [g] at hgps_pos; rw [hφ1] at hgps_pos; norm_num at hgps_pos)
  have hg_d : ∀ p ∈ Ioo ps p1, HasDerivAt g (2 * φ p * φp p) p := fun p hp =>
    ((hder p ⟨lt_of_le_of_lt hps_m.1 hp.1, hp.2.trans hp1.2⟩).1.pow 2).congr_deriv (by ring)
  obtain ⟨p0, hp0, hslope⟩ := exists_deriv_eq_slope g hps_lt
    (hg_c.mono (Icc_subset_Icc_left hps_m.1))
    (fun p hp => (hg_d p hp).differentiableAt.differentiableWithinAt)
  rw [(hg_d p0 hp0).deriv] at hslope
  have hgp1 : g p1 = 0 := by dsimp [g]; rw [hφ1]; norm_num
  rw [hgp1, zero_sub] at hslope
  have hneg_val : 2 * φ p0 * φp p0 < 0 := by
    rw [hslope]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  exact ⟨p0, ⟨lt_of_le_of_lt hps_m.1 hp0.1, hp0.2.trans hp1.2⟩, by linarith⟩


private lemma asymp_integrand_err
    (hpv hqv Hpv φv φpv a τ τ' c0 C Mφ Mφp q : ℝ)
    (hτ : 0 < τ) (hτ' : τ < τ') (hc0 : 0 < c0) (hC : 0 ≤ C)
    (hMφ_nn : 0 ≤ Mφ) (hMφp_nn : 0 ≤ Mφp) (hq_nn : 0 ≤ q)
    (hHp_l : c0 ≤ Hpv) (hhp_l : c0 ≤ hpv)
    (hφ_bd : |φv| ≤ Mφ) (hφp_bd : |φpv| ≤ Mφp)
    (he_hp : |(hpv - Hpv) - a * φpv * Real.exp (-τ * q)| ≤ C * Real.exp (-τ' * q))
    (he_hq : |hqv + a * τ * φv * Real.exp (-τ * q)| ≤ C * Real.exp (-τ' * q)) :
    let δ := τ' - τ
    let A := |a| * Mφp + C
    let B := |a| * τ * Mφ + C
    let K := (2 * |a| * Mφp * C + C ^ 2) / c0 ^ 3 + A ^ 3 / c0 ^ 4 +
      (2 * |a| * τ * Mφ * C + C ^ 2) / c0 + B ^ 2 * A / c0 ^ 2
    |Real.exp (2 * τ * q) * ((hpv - Hpv) ^ 2 / (hpv * Hpv ^ 2) - hqv ^ 2 / hpv) -
      a ^ 2 * (φpv ^ 2 / Hpv ^ 3 - τ ^ 2 * φv ^ 2 / Hpv)| ≤ K * Real.exp (-min δ τ * q) := by
  intro δ A B K
  have hδ_pos : 0 < δ := sub_pos.mpr hτ'
  have heτ : 0 < Real.exp (-τ * q) := Real.exp_pos _
  have heδ_le : Real.exp (-δ * q) ≤ Real.exp (-min δ τ * q) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_left δ τ])
  have heτ_le : Real.exp (-τ * q) ≤ Real.exp (-min δ τ * q) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_right δ τ])
  have heδ_le1 : Real.exp (-δ * q) ≤ 1 := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by nlinarith)
  set u := Real.exp (τ * q) * (hpv - Hpv)
  set v := Real.exp (τ * q) * hqv
  set u0 := a * φpv
  set v0 := -a * τ * φv
  have hcu_nn : 0 ≤ 2 * |a| * Mφp * C + C ^ 2 := by positivity
  have hcv_nn : 0 ≤ 2 * |a| * τ * Mφ * C + C ^ 2 := by positivity
  have hA_nn : 0 ≤ A := by dsimp [A]; positivity
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  have hemin_nn : 0 ≤ Real.exp (-min δ τ * q) := (Real.exp_pos _).le
  have hhp0 : 0 < hpv := lt_of_lt_of_le hc0 hhp_l
  have hHp0 : 0 < Hpv := lt_of_lt_of_le hc0 hHp_l
  have hu_err : |u - u0| ≤ C * Real.exp (-δ * q) := by
    have he : u - u0 = Real.exp (τ * q) * ((hpv - Hpv) - a * φpv * Real.exp (-τ * q)) := by
      dsimp [u, u0]
      rw [mul_sub, mul_sub, show Real.exp (τ * q) * (a * φpv * Real.exp (-τ * q)) =
        a * φpv * (Real.exp (τ * q) * Real.exp (-τ * q)) by ring, ← Real.exp_add]
      simp; ring
    rw [he, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (τ * q) * |(hpv - Hpv) - a * φpv * Real.exp (-τ * q)|
        ≤ Real.exp (τ * q) * (C * Real.exp (-τ' * q)) := mul_le_mul_of_nonneg_left he_hp (Real.exp_pos _).le
      _ = C * (Real.exp (τ * q) * Real.exp (-τ' * q)) := by ring
      _ = C * Real.exp (-δ * q) := by rw [← Real.exp_add]; congr 2; dsimp [δ]; ring
  have hv_err : |v - v0| ≤ C * Real.exp (-δ * q) := by
    have he : v - v0 = Real.exp (τ * q) * (hqv + a * τ * φv * Real.exp (-τ * q)) := by
      dsimp [v, v0]
      rw [mul_add, show Real.exp (τ * q) * (a * τ * φv * Real.exp (-τ * q)) =
        a * τ * φv * (Real.exp (τ * q) * Real.exp (-τ * q)) by ring, ← Real.exp_add]
      simp
    rw [he, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (τ * q) * |hqv + a * τ * φv * Real.exp (-τ * q)|
        ≤ Real.exp (τ * q) * (C * Real.exp (-τ' * q)) := mul_le_mul_of_nonneg_left he_hq (Real.exp_pos _).le
      _ = C * (Real.exp (τ * q) * Real.exp (-τ' * q)) := by ring
      _ = C * Real.exp (-δ * q) := by rw [← Real.exp_add]; congr 2; dsimp [δ]; ring
  have hu0_bd : |u0| ≤ |a| * Mφp := by
    dsimp [u0]; rw [abs_mul]; exact mul_le_mul_of_nonneg_left hφp_bd (abs_nonneg a)
  have hv0_bd : |v0| ≤ |a| * τ * Mφ := by
    dsimp [v0]; rw [abs_mul, abs_mul, abs_neg, abs_of_pos hτ]
    exact mul_le_mul_of_nonneg_left hφ_bd (by positivity)
  have hu_bd : |u| ≤ A := by
    have htri := abs_add_le (u - u0) u0; simp only [sub_add_cancel] at htri
    have h1 : C * Real.exp (-δ * q) ≤ C := by simpa using mul_le_mul_of_nonneg_left heδ_le1 hC
    dsimp [A]; linarith
  have hv_bd : |v| ≤ B := by
    have htri := abs_add_le (v - v0) v0; simp only [sub_add_cancel] at htri
    have h1 : C * Real.exp (-δ * q) ≤ C := by simpa using mul_le_mul_of_nonneg_left heδ_le1 hC
    dsimp [B]; linarith
  have hdiff_hp : |hpv - Hpv| ≤ A * Real.exp (-τ * q) := by
    have : hpv - Hpv = Real.exp (-τ * q) * u := by
      dsimp [u]; rw [← mul_assoc, ← Real.exp_add]; simp
    rw [this, abs_mul, abs_of_pos heτ, mul_comm]
    exact mul_le_mul_of_nonneg_right hu_bd heτ.le
  have hu2_err : |u ^ 2 - u0 ^ 2| ≤ (2 * |a| * Mφp * C + C ^ 2) * Real.exp (-δ * q) := by
    rw [show u ^ 2 - u0 ^ 2 = (u - u0) * (2 * u0 + (u - u0)) by ring, abs_mul]
    have hsum_bd : |2 * u0 + (u - u0)| ≤ 2 * |a| * Mφp + C := by
      have ha := abs_add_le (2 * u0) (u - u0)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ha
      have h1 : C * Real.exp (-δ * q) ≤ C := by simpa using mul_le_mul_of_nonneg_left heδ_le1 hC
      linarith
    calc |u - u0| * |2 * u0 + (u - u0)|
        ≤ (C * Real.exp (-δ * q)) * (2 * |a| * Mφp + C) :=
          mul_le_mul hu_err hsum_bd (abs_nonneg _) (mul_nonneg hC (Real.exp_pos _).le)
      _ = (2 * |a| * Mφp * C + C ^ 2) * Real.exp (-δ * q) := by ring
  have hv2_err : |v ^ 2 - v0 ^ 2| ≤ (2 * |a| * τ * Mφ * C + C ^ 2) * Real.exp (-δ * q) := by
    rw [show v ^ 2 - v0 ^ 2 = (v - v0) * (2 * v0 + (v - v0)) by ring, abs_mul]
    have hsum_bd : |2 * v0 + (v - v0)| ≤ 2 * |a| * τ * Mφ + C := by
      have ha := abs_add_le (2 * v0) (v - v0)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ha
      have h1 : C * Real.exp (-δ * q) ≤ C := by simpa using mul_le_mul_of_nonneg_left heδ_le1 hC
      linarith
    calc |v - v0| * |2 * v0 + (v - v0)|
        ≤ (C * Real.exp (-δ * q)) * (2 * |a| * τ * Mφ + C) :=
          mul_le_mul hv_err hsum_bd (abs_nonneg _) (mul_nonneg hC (Real.exp_pos _).le)
      _ = (2 * |a| * τ * Mφ * C + C ^ 2) * Real.exp (-δ * q) := by ring
  have hscale : Real.exp (2 * τ * q) * ((hpv - Hpv) ^ 2 / (hpv * Hpv ^ 2) - hqv ^ 2 / hpv) =
      u ^ 2 / (hpv * Hpv ^ 2) - v ^ 2 / hpv := by
    have he2 : Real.exp (2 * τ * q) = Real.exp (τ * q) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
    dsimp [u, v]; rw [he2]; ring
  have htarget : a ^ 2 * (φpv ^ 2 / Hpv ^ 3 - τ ^ 2 * φv ^ 2 / Hpv) =
      u0 ^ 2 / Hpv ^ 3 - v0 ^ 2 / Hpv := by dsimp [u0, v0]; ring
  rw [hscale, htarget, show (u ^ 2 / (hpv * Hpv ^ 2) - v ^ 2 / hpv) - (u0 ^ 2 / Hpv ^ 3 - v0 ^ 2 / Hpv) =
      ((u ^ 2 - u0 ^ 2) / Hpv ^ 3 - u ^ 2 * (hpv - Hpv) / (hpv * Hpv ^ 3)) -
      ((v ^ 2 - v0 ^ 2) / Hpv - v ^ 2 * (hpv - Hpv) / (hpv * Hpv)) by field_simp [hhp0.ne', hHp0.ne']; ring]
  have hc03 : c0 ^ 3 ≤ Hpv ^ 3 := pow_le_pow_left₀ hc0.le hHp_l 3
  have hc03_pos : 0 < c0 ^ 3 := pow_pos hc0 3
  have h1 : |(u ^ 2 - u0 ^ 2) / Hpv ^ 3| ≤ (2 * |a| * Mφp * C + C ^ 2) / c0 ^ 3 * Real.exp (-min δ τ * q) := by
    rw [abs_div, abs_of_pos (pow_pos hHp0 3)]
    have hd := div_le_div₀ (mul_nonneg hcu_nn hemin_nn)
      (hu2_err.trans (mul_le_mul_of_nonneg_left heδ_le hcu_nn)) hc03_pos hc03
    rwa [mul_div_right_comm] at hd
  have h2 : |u ^ 2 * (hpv - Hpv) / (hpv * Hpv ^ 3)| ≤ A ^ 3 / c0 ^ 4 * Real.exp (-min δ τ * q) := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hhp0 (pow_pos hHp0 3)), abs_of_nonneg (sq_nonneg u)]
    have hu2 : u ^ 2 ≤ A ^ 2 := by rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg u) hu_bd 2
    have hnum := mul_le_mul hu2 (hdiff_hp.trans (mul_le_mul_of_nonneg_left heτ_le hA_nn)) (abs_nonneg _) (sq_nonneg A)
    have hden := mul_le_mul hhp_l hc03 hc03_pos.le hhp0.le
    have hdiv := div_le_div₀ (mul_nonneg (sq_nonneg A) (mul_nonneg hA_nn hemin_nn)) hnum (mul_pos hc0 hc03_pos) hden
    rwa [show A ^ 2 * (A * Real.exp (-min δ τ * q)) / (c0 * c0 ^ 3) = A ^ 3 / c0 ^ 4 * Real.exp (-min δ τ * q) by ring] at hdiv
  have h3 : |(v ^ 2 - v0 ^ 2) / Hpv| ≤ (2 * |a| * τ * Mφ * C + C ^ 2) / c0 * Real.exp (-min δ τ * q) := by
    rw [abs_div, abs_of_pos hHp0]
    have hd := div_le_div₀ (mul_nonneg hcv_nn hemin_nn)
      (hv2_err.trans (mul_le_mul_of_nonneg_left heδ_le hcv_nn)) hc0 hHp_l
    rwa [mul_div_right_comm] at hd
  have h4 : |v ^ 2 * (hpv - Hpv) / (hpv * Hpv)| ≤ B ^ 2 * A / c0 ^ 2 * Real.exp (-min δ τ * q) := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hhp0 hHp0), abs_of_nonneg (sq_nonneg v)]
    have hv2 : v ^ 2 ≤ B ^ 2 := by rw [← sq_abs v]; exact pow_le_pow_left₀ (abs_nonneg v) hv_bd 2
    have hnum := mul_le_mul hv2 (hdiff_hp.trans (mul_le_mul_of_nonneg_left heτ_le hA_nn)) (abs_nonneg _) (sq_nonneg B)
    have hden := mul_le_mul hhp_l hHp_l hc0.le hhp0.le
    have hdiv := div_le_div₀ (mul_nonneg (sq_nonneg B) (mul_nonneg hA_nn hemin_nn)) hnum (mul_pos hc0 hc0) hden
    rwa [show B ^ 2 * (A * Real.exp (-min δ τ * q)) / (c0 * c0) = B ^ 2 * A / c0 ^ 2 * Real.exp (-min δ τ * q) by ring] at hdiv
  have htri := abs_sub ((u ^ 2 - u0 ^ 2) / Hpv ^ 3 - u ^ 2 * (hpv - Hpv) / (hpv * Hpv ^ 3))
      ((v ^ 2 - v0 ^ 2) / Hpv - v ^ 2 * (hpv - Hpv) / (hpv * Hpv))
  have ht1 := abs_sub ((u ^ 2 - u0 ^ 2) / Hpv ^ 3) (u ^ 2 * (hpv - Hpv) / (hpv * Hpv ^ 3))
  have ht2 := abs_sub ((v ^ 2 - v0 ^ 2) / Hpv) (v ^ 2 * (hpv - Hpv) / (hpv * Hpv))
  dsimp [K]; linarith

/-- Conjunct 5: Final nonexistence contradiction in Theorem 1.3 (`t:main`). -/
private lemma nonexistence_from_asymp
    (hp hq : ℝ → ℝ → ℝ) (Hp φ φp : ℝ → ℝ) (a τ τ' c0 M0 C : ℝ)
    (ha : a ≠ 0) (hτ : 0 < τ) (hτ' : τ < τ') (hc0 : 0 < c0) (hM0 : 0 < M0) (hC : 0 ≤ C)
    (hHp_c : ContinuousOn Hp (Icc 0 1))
    (hφ_c : ContinuousOn φ (Icc 0 1))
    (hφp_c : ContinuousOn φp (Icc 0 1))
    (hh_c : ∀ q : ℝ, 0 ≤ q → ContinuousOn (hp q) (Icc 0 1) ∧ ContinuousOn (hq q) (Icc 0 1))
    (hHp_b : ∀ p ∈ Icc 0 1, c0 ≤ Hp p ∧ Hp p ≤ M0)
    (hasym : ∀ q : ℝ, 0 ≤ q → ∀ p ∈ Icc 0 1,
      c0 ≤ hp q p ∧ hp q p ≤ M0 ∧
      |(hp q p - Hp p) - a * φp p * Real.exp (-τ * q)| ≤ C * Real.exp (-τ' * q) ∧
      |hq q p + a * τ * φ p * Real.exp (-τ * q)| ≤ C * Real.exp (-τ' * q))
    (hsl : ∀ p ∈ Icc 0 1,
      ∫ p' in (0 : ℝ)..p, (φp p' ^ 2 / Hp p' ^ 3 - τ ^ 2 * φ p' ^ 2 / Hp p') =
        φ p * φp p / Hp p ^ 3)
    (hneg : ∃ p0 ∈ Ioo 0 1, φ p0 * φp p0 < 0)
    (hΦ_nn : ∀ q : ℝ, 0 ≤ q → ∀ p ∈ Icc 0 1, 0 ≤ OMA.S_arxiv_2001_10447_c2.flowFlux hp hq Hp q p) :
    False := by
  obtain ⟨p0, hp0, hφ_neg⟩ := hneg
  have hp0_m : p0 ∈ Icc 0 1 := Ioo_subset_Icc_self hp0
  have hHp0_pos : 0 < Hp p0 := lt_of_lt_of_le hc0 (hHp_b p0 hp0_m).1
  let L : ℝ := a ^ 2 * (φ p0 * φp p0 / Hp p0 ^ 3)
  have hL_neg : L < 0 := by
    dsimp [L]; exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ha) (div_neg_of_neg_of_pos hφ_neg (pow_pos hHp0_pos 3))
  -- Bounds on |φ| and |φp| over [0, 1]
  obtain ⟨Mφ0, hMφ0⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_c
  obtain ⟨Mφp0, hMφp0⟩ := isCompact_Icc.exists_bound_of_continuousOn hφp_c
  let Mφ : ℝ := max Mφ0 0
  let Mφp : ℝ := max Mφp0 0
  have hMφ : ∀ p ∈ Icc 0 1, |φ p| ≤ Mφ := fun p hp => (hMφ0 p hp).trans (le_max_left _ _)
  have hMφp : ∀ p ∈ Icc 0 1, |φp p| ≤ Mφp := fun p hp => (hMφp0 p hp).trans (le_max_left _ _)
  let δ : ℝ := τ' - τ
  have hδ_pos : 0 < δ := sub_pos.mpr hτ'
  -- Uniform error bound on e^(2τq) * integrand(q, p) - a² * (φp²/Hp³ - τ² φ²/Hp) for q ≥ 0
  let A : ℝ := |a| * Mφp + C
  let B : ℝ := |a| * τ * Mφ + C
  let K : ℝ := (2 * |a| * Mφp * C + C ^ 2) / c0 ^ 3 + A ^ 3 / c0 ^ 4 + (2 * |a| * τ * Mφ * C + C ^ 2) / c0 + B ^ 2 * A / c0 ^ 2
  have hK_nn : 0 ≤ K := by dsimp [K, A, B]; positivity
  have herr_pt : ∀ q : ℝ, 0 ≤ q → ∀ p ∈ Icc 0 1,
      |Real.exp (2 * τ * q) * ((hp q p - Hp p) ^ 2 / (hp q p * Hp p ^ 2) - hq q p ^ 2 / hp q p) -
        a ^ 2 * (φp p ^ 2 / Hp p ^ 3 - τ ^ 2 * φ p ^ 2 / Hp p)| ≤ K * Real.exp (-min δ τ * q) :=
    fun q hq_nn p hp_m => asymp_integrand_err (hp q p) (hq q p) (Hp p) (φ p) (φp p) a τ τ' c0 C Mφ Mφp q
      hτ hτ' hc0 hC (le_max_right _ _) (le_max_right _ _) hq_nn (hHp_b p hp_m).1 (hasym q hq_nn p hp_m).1
      (hMφ p hp_m) (hMφp p hp_m) (hasym q hq_nn p hp_m).2.2.1 (hasym q hq_nn p hp_m).2.2.2
  -- Choose q large enough so K * e^(-min(δ, τ) * q) < -L
  let η : ℝ := min δ τ
  have hη_pos : 0 < η := lt_min hδ_pos hτ
  let q : ℝ := max 0 ((Real.log ((K + 1) / (-L)) + 1) / η)
  have hq_nn : 0 ≤ q := le_max_left _ _
  have hsmall : K * Real.exp (-η * q) < -L := by
    have hq_ge : (Real.log ((K + 1) / (-L)) + 1) / η ≤ q := le_max_right _ _
    have h1 : Real.log ((K + 1) / (-L)) < η * q := by
      have := (div_le_iff₀ hη_pos).mp hq_ge; linarith
    have h2 : (K + 1) / (-L) < Real.exp (η * q) := by
      rw [← Real.exp_log (div_pos (by linarith) (by linarith))]
      exact Real.exp_lt_exp.mpr h1
    have h3 : K * Real.exp (-η * q) < (K + 1) * Real.exp (-η * q) :=
      mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos (-η * q))
    have h4 : (K + 1) * Real.exp (-η * q) < -L := by
      have hm : K + 1 < Real.exp (η * q) * (-L) := (div_lt_iff₀ (by linarith)).mp h2
      have hmul := mul_lt_mul_of_pos_right hm (Real.exp_pos (-η * q))
      have hcancel : Real.exp (η * q) * (-L) * Real.exp (-η * q) = -L := by
        calc Real.exp (η * q) * (-L) * Real.exp (-η * q)
            = -L * (Real.exp (η * q) * Real.exp (-η * q)) := by ring
          _ = -L * 1 := by rw [← Real.exp_add]; simp
          _ = -L := mul_one _
      rwa [hcancel] at hmul
    linarith
  -- Integrate error over [0, p0]
  have hint_f : IntervalIntegrable
      (fun p' => Real.exp (2 * τ * q) * ((hp q p' - Hp p') ^ 2 / (hp q p' * Hp p' ^ 2) - hq q p' ^ 2 / hp q p'))
      MeasureTheory.volume 0 p0 := by
    have hcs := hh_c q hq_nn
    refine (continuousOn_const.mul ((((hcs.1.sub hHp_c).pow 2).div (hcs.1.mul (hHp_c.pow 2))
      (fun p hp => mul_ne_zero (by linarith [(hasym q hq_nn p hp).1]) (pow_ne_zero 2 (by linarith [(hHp_b p hp).1])))).sub
      ((hcs.2.pow 2).div hcs.1 (fun p hp => by linarith [(hasym q hq_nn p hp).1])))).mono
      (Icc_subset_Icc_right hp0.2.le) |>.intervalIntegrable_of_Icc hp0.1.le
  have hint_g : IntervalIntegrable
      (fun p' => a ^ 2 * (φp p' ^ 2 / Hp p' ^ 3 - τ ^ 2 * φ p' ^ 2 / Hp p'))
      MeasureTheory.volume 0 p0 := by
    refine (continuousOn_const.mul (((hφp_c.pow 2).div (hHp_c.pow 3)
      (fun p hp => pow_ne_zero 3 (by linarith [(hHp_b p hp).1]))).sub
      ((continuousOn_const.mul (hφ_c.pow 2)).div hHp_c (fun p hp => by linarith [(hHp_b p hp).1])))).mono
      (Icc_subset_Icc_right hp0.2.le) |>.intervalIntegrable_of_Icc hp0.1.le
  have hdiff_le : |Real.exp (2 * τ * q) * OMA.S_arxiv_2001_10447_c2.flowFlux hp hq Hp q p0 - L| ≤
      K * Real.exp (-η * q) * p0 := by
    have hval1 : Real.exp (2 * τ * q) * OMA.S_arxiv_2001_10447_c2.flowFlux hp hq Hp q p0 =
        ∫ p' in (0 : ℝ)..p0, Real.exp (2 * τ * q) *
          ((hp q p' - Hp p') ^ 2 / (hp q p' * Hp p' ^ 2) - hq q p' ^ 2 / hp q p') := by
      unfold OMA.S_arxiv_2001_10447_c2.flowFlux
      exact (intervalIntegral.integral_const_mul _ _).symm
    have hval2 : L = ∫ p' in (0 : ℝ)..p0, a ^ 2 * (φp p' ^ 2 / Hp p' ^ 3 - τ ^ 2 * φ p' ^ 2 / Hp p') := by
      rw [intervalIntegral.integral_const_mul, hsl p0 hp0_m]
    rw [hval1, hval2, ← intervalIntegral.integral_sub hint_f hint_g]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := K * Real.exp (-η * q))
      (fun p' hp' => by
        rw [uIoc_of_le hp0.1.le] at hp'
        rw [Real.norm_eq_abs]; exact herr_pt q hq_nn p' ⟨hp'.1.le, hp'.2.trans hp0.2.le⟩)
    simpa [Real.norm_eq_abs, abs_of_pos hp0.1] using hbd
  have hΦ_neg : Real.exp (2 * τ * q) * OMA.S_arxiv_2001_10447_c2.flowFlux hp hq Hp q p0 < 0 := by
    have h1 := (abs_le.mp hdiff_le).2
    have h2 : K * Real.exp (-η * q) * p0 ≤ K * Real.exp (-η * q) := by
      have := mul_le_mul_of_nonneg_left hp0.2.le (mul_nonneg hK_nn (Real.exp_pos (-η * q)).le)
      rwa [mul_one] at this
    linarith
  have hΦ_ge : 0 ≤ Real.exp (2 * τ * q) * OMA.S_arxiv_2001_10447_c2.flowFlux hp hq Hp q p0 :=
    mul_nonneg (Real.exp_pos _).le (hΦ_nn q hq_nn p0 hp0_m)
  linarith

end Arxiv200110447Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2001_10447_c2.main :=
  ⟨Arxiv200110447Proof.parent_identity,
   Arxiv200110447Proof.prop_ffff,
   Arxiv200110447Proof.strip_max_principle,
   Arxiv200110447Proof.sl_identity_and_sign_change,
   Arxiv200110447Proof.nonexistence_from_asymp⟩
