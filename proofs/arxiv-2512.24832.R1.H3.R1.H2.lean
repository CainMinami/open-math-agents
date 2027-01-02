import OMAReductions.R_arxiv_2512_24832_R1_H3_R1

-- Step arxiv-2512.24832.R1.H3.R1.H2: hypothesis H2 of reduction arxiv-2512.24832.R1.H3.R1
-- Credit: @CainMinami
-- Based on Sagmeister and Swanepoel, Penny graphs in the hyperbolic plane (arXiv:2512.24832)
-- Reuses hyperboloid/Delaunay/ZMod2-homology/Boroczky/Stokes/rhombus core from arxiv-2512.24832.R1.H4.R1.H3 (PR #428795)

namespace OMA.P_arxiv_2512_24832_R1_H3_R1_H2

open Real Set OMA.S_arxiv_2512_24832 OMA.R_arxiv_2512_24832_R1_H3_R1

/-! ## Part 1: Algebraic constants and rational bounds on [76217/100000, 76218/100000] -/

noncomputable def alpha (d : ℝ) : ℝ := arccos (cosh d / (1 + cosh d))
noncomputable def alpha4 (d : ℝ) : ℝ := arccos ((cosh d - 1) / (1 + cosh d))
noncomputable def uVal (d : ℝ) : ℝ := arctan (sqrt ((cosh d - 1) / 2))
noncomputable def cR0 (d : ℝ) : ℝ := sqrt ((1 + 2 * cosh d) / 3)
noncomputable def areaConst (d : ℝ) : ℝ := (π - 3 * alpha d) / (3 * alpha d)

lemma one_lt_cosh_of_pos {d : ℝ} (hd : 0 < d) : 1 < cosh d := by
  rw [← cosh_zero]
  exact cosh_strictMonoOn (by simp) (by simp [hd.le]) hd

lemma alpha_pos (d : ℝ) : 0 < alpha d := by
  dsimp [alpha]
  have hc : 0 < cosh d := cosh_pos d
  exact arccos_pos.mpr ((div_lt_one (by positivity)).2 (by linarith))

lemma alpha_lt_pi_div_three {d : ℝ} (hd : 0 < d) : alpha d < π / 3 := by
  dsimp [alpha]
  have h1 : 1 < cosh d := one_lt_cosh_of_pos hd
  have hfrac : (1 / 2 : ℝ) < cosh d / (1 + cosh d) := by
    rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
  have hmem : cosh d / (1 + cosh d) ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith [div_nonneg (cosh_pos d).le (by positivity : (0 : ℝ) ≤ 1 + cosh d)],
     (div_le_one (by positivity)).2 (by linarith)⟩
  have hpi3 : arccos (1 / 2 : ℝ) = π / 3 := by
    rw [← cos_pi_div_three, arccos_cos (by positivity) (by linarith [pi_pos])]
  rw [← hpi3]
  exact strictAntiOn_arccos ⟨by norm_num, by norm_num⟩ hmem hfrac

private lemma nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} (h0 : 0 ≤ f 0)
    (hd : ∀ t, HasDerivAt f (f' t) t) (hpos : ∀ t, 0 ≤ t → 0 ≤ f' t) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ f x := by
  have hm : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hd t).deriv]; exact hpos t (le_of_lt (by simpa using ht)))
  exact h0.trans (hm (by simp) hx hx)

lemma sin_le_id_nonneg {x : ℝ} (hx : 0 ≤ x) : sin x ≤ x := by
  have h := nonneg_of_deriv_nonneg (f := fun t => t - sin t) (f' := fun t => 1 - cos t)
    (by simp) (fun t => (hasDerivAt_id t).sub (hasDerivAt_sin t))
    (fun t _ => by linarith [cos_le_one t]) hx
  linarith

lemma cos_ge_taylor2 {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 ≤ cos x := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => cos t - (1 - t ^ 2 / 2)) (f' := fun t => t - sin t)
    (by simp)
    (fun t => ((hasDerivAt_cos t).sub ((hasDerivAt_const t (1 : ℝ)).sub
      ((hasDerivAt_pow 2 t).div_const 2))).congr_deriv (by ring))
    (fun t ht => by linarith [sin_le_id_nonneg ht]) hx
  linarith

lemma sin_ge_taylor3 {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ sin x := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => sin t - (t - t ^ 3 / 6)) (f' := fun t => cos t - (1 - t ^ 2 / 2))
    (by simp)
    (fun t => ((hasDerivAt_sin t).sub ((hasDerivAt_id t).sub
      ((hasDerivAt_pow 3 t).div_const 6))).congr_deriv (by ring))
    (fun t ht => by linarith [cos_ge_taylor2 ht]) hx
  linarith

lemma cos_le_taylor4 {x : ℝ} (hx : 0 ≤ x) : cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - cos t) (f' := fun t => sin t - (t - t ^ 3 / 6))
    (by simp)
    (fun t => ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
      ((hasDerivAt_pow 4 t).div_const 24)).sub (hasDerivAt_cos t)).congr_deriv (by ring))
    (fun t ht => by linarith [sin_ge_taylor3 ht]) hx
  linarith

lemma sin_le_taylor5 {x : ℝ} (hx : 0 ≤ x) : sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => t - t ^ 3 / 6 + t ^ 5 / 120 - sin t)
    (f' := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - cos t)
    (by simp)
    (fun t => ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
      ((hasDerivAt_pow 5 t).div_const 120)).sub (hasDerivAt_sin t)).congr_deriv (by ring))
    (fun t ht => by linarith [cos_le_taylor4 ht]) hx
  linarith

lemma cos_ge_taylor6 {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ cos x := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (f' := fun t => t - t ^ 3 / 6 + t ^ 5 / 120 - sin t)
    (by simp)
    (fun t => ((hasDerivAt_cos t).sub ((((hasDerivAt_const t (1 : ℝ)).sub
      ((hasDerivAt_pow 2 t).div_const 2)).add ((hasDerivAt_pow 4 t).div_const 24)).sub
      ((hasDerivAt_pow 6 t).div_const 720))).congr_deriv (by ring))
    (fun t ht => by linarith [sin_le_taylor5 ht]) hx
  linarith

lemma sin_ge_taylor7 {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ sin x := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
    (f' := fun t => cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (by simp)
    (fun t => ((hasDerivAt_sin t).sub ((((hasDerivAt_id t).sub
      ((hasDerivAt_pow 3 t).div_const 6)).add ((hasDerivAt_pow 5 t).div_const 120)).sub
      ((hasDerivAt_pow 7 t).div_const 5040))).congr_deriv (by ring))
    (fun t ht => by linarith [cos_ge_taylor6 ht]) hx
  linarith

lemma cos_le_taylor8 {x : ℝ} (hx : 0 ≤ x) :
    cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - cos t)
    (f' := fun t => sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
    (by simp)
    (fun t => (((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
      ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).add
      ((hasDerivAt_pow 8 t).div_const 40320)).sub (hasDerivAt_cos t) |>.congr_deriv (by ring))
    (fun t ht => by linarith [sin_ge_taylor7 ht]) hx
  linarith

lemma arctan_le_of_mul_cos_le {y a : ℝ} (ha0 : 0 ≤ a) (ha : a < π / 2)
    (h : y * cos a ≤ sin a) : arctan y ≤ a := by
  have hcos : 0 < cos a := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], ha⟩
  have htan : y ≤ tan a := by
    rw [tan_eq_sin_div_cos, le_div_iff₀ hcos]; exact h
  rw [← arctan_tan (by linarith [pi_pos]) ha]
  exact arctan_strictMono.monotone htan

lemma arctan_le_of_taylor {y a : ℝ} (hy : 0 ≤ y) (ha0 : 0 ≤ a) (ha : a < π / 2)
    (h : y * (1 - a ^ 2 / 2 + a ^ 4 / 24 - a ^ 6 / 720 + a ^ 8 / 40320) ≤
      a - a ^ 3 / 6 + a ^ 5 / 120 - a ^ 7 / 5040) : arctan y ≤ a := by
  apply arctan_le_of_mul_cos_le ha0 ha
  have h1 : y * cos a ≤ y * (1 - a ^ 2 / 2 + a ^ 4 / 24 - a ^ 6 / 720 + a ^ 8 / 40320) :=
    mul_le_mul_of_nonneg_left (cos_le_taylor8 ha0) hy
  linarith [sin_ge_taylor7 ha0]

lemma cosh_76217_gt : (1304786 / 1000000 : ℝ) < cosh (76217 / 100000 : ℝ) := by
  let x : ℝ := 76217 / 100000
  have h1 := Real.exp_bound (x := x) (by norm_num [x]) (n := 10) (by norm_num)
  have h2 := Real.exp_bound (x := -x) (by norm_num [x]) (n := 10) (by norm_num)
  rw [abs_le] at h1 h2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1 h2
  rw [cosh_eq]
  dsimp only [x] at h1 h2 ⊢
  norm_num at h1 h2 ⊢
  linarith

lemma cosh_76218_lt : cosh (76218 / 100000 : ℝ) < 1304797 / 1000000 := by
  let x : ℝ := 76218 / 100000
  have h1 := Real.exp_bound (x := x) (by norm_num [x]) (n := 8) (by norm_num)
  have h2 := Real.exp_bound (x := -x) (by norm_num [x]) (n := 8) (by norm_num)
  rw [abs_le] at h1 h2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1 h2
  rw [cosh_eq]
  dsimp only [x] at h1 h2 ⊢
  norm_num at h1 h2 ⊢
  linarith

lemma cosh_band_bounds {d : ℝ} (hd1 : 76217 / 100000 ≤ d) (hd2 : d ≤ 76218 / 100000) :
    (1304786 / 1000000 : ℝ) < cosh d ∧ cosh d < 1304797 / 1000000 := by
  have hd0 : 0 ≤ d := by linarith
  refine ⟨lt_of_lt_of_le cosh_76217_gt (cosh_strictMonoOn.monotoneOn (by norm_num) (by simp [hd0]) hd1),
    lt_of_le_of_lt (cosh_strictMonoOn.monotoneOn (by simp [hd0]) (by norm_num) hd2) cosh_76218_lt⟩

lemma cos_alpha_band {d : ℝ} (hd1 : 76217 / 100000 ≤ d) (hd2 : d ≤ 76218 / 100000) :
    cos (alpha d) = cosh d / (1 + cosh d) ∧
    (566120 / 1000000 : ℝ) < cos (alpha d) ∧ cos (alpha d) < 566123 / 1000000 := by
  obtain ⟨hc1, hc2⟩ := cosh_band_bounds hd1 hd2
  have hca : cos (alpha d) = cosh d / (1 + cosh d) := by
    dsimp [alpha]
    exact cos_arccos (by linarith [div_nonneg (cosh_pos d).le (by positivity : (0 : ℝ) ≤ 1 + cosh d)])
      ((div_le_one (by positivity)).2 (by linarith))
  refine ⟨hca, ?_, ?_⟩
  · rw [hca, div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
  · rw [hca, div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith

lemma alpha_band_bounds {d : ℝ} (hd1 : 76217 / 100000 ≤ d) (hd2 : d ≤ 76218 / 100000) :
    (9689 / 10000 : ℝ) < alpha d ∧ alpha d < 969008 / 1000000 := by
  obtain ⟨_, hx1, hx2⟩ := cos_alpha_band hd1 hd2
  have ha0 : 0 ≤ alpha d := (alpha_pos d).le
  have haπ : alpha d ≤ π := arccos_le_pi _
  have hpi_gt : (314 / 100 : ℝ) < π := by linarith [pi_gt_d2]
  have hcos_lo : cos (alpha d) < cos (9689 / 10000 : ℝ) := by
    have h := cos_ge_taylor6 (x := 9689 / 10000) (by norm_num)
    norm_num at h; linarith
  have hcos_hi : cos (969008 / 1000000 : ℝ) < cos (alpha d) := by
    have h := cos_le_taylor8 (x := 969008 / 1000000) (by norm_num)
    norm_num at h; linarith
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    have := strictAntiOn_cos.antitoneOn ⟨ha0, haπ⟩ ⟨by norm_num, by linarith⟩ hle
    linarith
  · by_contra hle; push Not at hle
    have := strictAntiOn_cos.antitoneOn ⟨by norm_num, by linarith⟩ ⟨ha0, haπ⟩ hle
    linarith

lemma no_int_mul_alpha_eq_two_pi_band {d : ℝ} (hd1 : 76217 / 100000 ≤ d) (hd2 : d ≤ 76218 / 100000)
    (k : ℕ) : (k : ℝ) * alpha d ≠ 2 * π := by
  intro h
  obtain ⟨ha1, ha2⟩ := alpha_band_bounds hd1 hd2
  have hpi1 : (31415 / 10000 : ℝ) < π := by linarith [pi_gt_d4]
  have hpi2 : π < 31416 / 10000 := by linarith [pi_lt_d4]
  have hk_gt6 : 6 < k := by
    by_contra hk; push Not at hk
    have hkR : (k : ℝ) ≤ 6 := by exact_mod_cast hk
    have : (k : ℝ) * alpha d ≤ 6 * alpha d := mul_le_mul_of_nonneg_right hkR (alpha_pos d).le
    linarith
  have hk_lt7 : k < 7 := by
    by_contra hk; push Not at hk
    have hkR : (7 : ℝ) ≤ k := by exact_mod_cast hk
    have : 7 * alpha d ≤ (k : ℝ) * alpha d := mul_le_mul_of_nonneg_right hkR (alpha_pos d).le
    linarith
  omega

lemma A3_band_ge {d : ℝ} (hd1 : 76217 / 100000 ≤ d) (hd2 : d ≤ 76218 / 100000) :
    (2345 / 10000 : ℝ) ≤ π - 3 * alpha d := by
  obtain ⟨_, ha2⟩ := alpha_band_bounds hd1 hd2
  have hpi : (3141592 / 1000000 : ℝ) < π := by linarith [pi_gt_d6]
  linarith

lemma A4_band_ge {d : ℝ} (hd1 : 76217 / 100000 ≤ d) (hd2 : d ≤ 76218 / 100000) :
    ((2 * 2345 + 612) / 10000 : ℝ) ≤ 2 * π - 4 * alpha4 d := by
  obtain ⟨hc1, _⟩ := cosh_band_bounds hd1 hd2
  have hca4 : cos (alpha4 d) = (cosh d - 1) / (1 + cosh d) := by
    dsimp [alpha4]
    exact cos_arccos
      (by linarith [div_nonneg (by linarith : 0 ≤ cosh d - 1) (by linarith : 0 ≤ 1 + cosh d)])
      ((div_le_one (by linarith)).mpr (by linarith))
  have hc4_gt : (13224 / 100000 : ℝ) < cos (alpha4 d) := by
    rw [hca4, div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
  have ha4_lt : alpha4 d < 7191 / 5000 := by
    have hcos_hi := cos_le_taylor8 (x := 7191 / 5000) (by norm_num)
    norm_num at hcos_hi
    have hpi : (314 / 100 : ℝ) < π := by linarith [pi_gt_d2]
    by_contra hle; push Not at hle
    have := strictAntiOn_cos.antitoneOn ⟨by norm_num, by linarith⟩
      ⟨arccos_nonneg _, arccos_le_pi _⟩ hle
    change cos (alpha4 d) ≤ cos (7191 / 5000) at this
    linarith
  have hpi : (3141592 / 1000000 : ℝ) < π := by linarith [pi_gt_d6]
  linarith

lemma two_uVal_band_le {d : ℝ} (hd1 : 76217 / 100000 ≤ d) (hd2 : d ≤ 76218 / 100000) :
    2 * uVal d ≤ 7445 / 10000 := by
  obtain ⟨_, hc2⟩ := cosh_band_bounds hd1 hd2
  have hsq : sqrt ((cosh d - 1) / 2) ≤ 3904 / 10000 :=
    (sqrt_le_iff).mpr ⟨by norm_num, by linarith⟩
  have hle : uVal d ≤ arctan (3904 / 10000) := arctan_strictMono.monotone hsq
  have ha : arctan (3904 / 10000 : ℝ) ≤ 7445 / 20000 := by
    apply arctan_le_of_taylor (by norm_num) (by norm_num) (by linarith [pi_gt_d2])
    norm_num
  linarith

lemma cos_two_mul_eq (θ : ℝ) : cos (2 * θ) = 2 * cos θ ^ 2 - 1 := cos_two_mul θ

lemma cos_three_mul_eq (θ : ℝ) : cos (3 * θ) = 4 * cos θ ^ 3 - 3 * cos θ := by
  have h : 3 * θ = 2 * θ + θ := by ring
  rw [h, cos_add, cos_two_mul, sin_two_mul]
  linear_combination (-2 * cos θ) * sin_sq_add_cos_sq θ

lemma cos_four_mul_eq (θ : ℝ) : cos (4 * θ) = 2 * cos (2 * θ) ^ 2 - 1 := by
  have h : 4 * θ = 2 * (2 * θ) := by ring
  rw [h, cos_two_mul]

lemma cos_five_mul_eq (θ : ℝ) : cos (5 * θ) = 16 * cos θ ^ 5 - 20 * cos θ ^ 3 + 5 * cos θ := by
  have h : 5 * θ = 2 * θ + (2 * θ + θ) := by ring
  rw [h, cos_add, cos_add, sin_add, cos_two_mul, sin_two_mul]
  linear_combination (4 * cos θ - 12 * cos θ ^ 3) * sin_sq_add_cos_sq θ

lemma cos_six_mul_eq (θ : ℝ) : cos (6 * θ) = 2 * cos (3 * θ) ^ 2 - 1 := by
  have h : 6 * θ = 2 * (3 * θ) := by ring
  rw [h, cos_two_mul]

lemma cos_k_alpha_bounds {d : ℝ} (hd1 : 76217 / 100000 ≤ d) (hd2 : d ≤ 76218 / 100000) :
    (566120 / 1000000 : ℝ) ≤ cos (alpha d) ∧
    (-35902 / 100000 : ℝ) ≤ cos (2 * alpha d) ∧
    (-97263 / 100000 : ℝ) ≤ cos (3 * alpha d) ∧
    (-74225 / 100000 : ℝ) ≤ cos (4 * alpha d) ∧
    (13215 / 100000 : ℝ) ≤ cos (5 * alpha d) ∧
    (89185 / 100000 : ℝ) ≤ cos (6 * alpha d) := by
  obtain ⟨_, hx1, hx2⟩ := cos_alpha_band hd1 hd2
  set x := cos (alpha d)
  have h2lo : (-35902 / 100000 : ℝ) ≤ cos (2 * alpha d) := by
    rw [cos_two_mul_eq]; nlinarith
  have h2hi : cos (2 * alpha d) ≤ -35900 / 100000 := by
    rw [cos_two_mul_eq]; nlinarith
  have h3lo : (-97263 / 100000 : ℝ) ≤ cos (3 * alpha d) := by
    rw [cos_three_mul_eq]
    have hx3 : (566120 / 1000000 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hx1.le 3
    linarith
  have h3hi : cos (3 * alpha d) ≤ -97259 / 100000 := by
    rw [cos_three_mul_eq]
    have hx3 : x ^ 3 ≤ (566123 / 1000000 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) hx2.le 3
    linarith
  have h4lo : (-74225 / 100000 : ℝ) ≤ cos (4 * alpha d) := by
    rw [cos_four_mul_eq]; nlinarith
  have h5lo : (13215 / 100000 : ℝ) ≤ cos (5 * alpha d) := by
    rw [cos_five_mul_eq]
    have hx3 : x ^ 3 ≤ (566123 / 1000000 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) hx2.le 3
    have hx5 : (566120 / 1000000 : ℝ) ^ 5 ≤ x ^ 5 := pow_le_pow_left₀ (by norm_num) hx1.le 5
    linarith
  have h6lo : (89185 / 100000 : ℝ) ≤ cos (6 * alpha d) := by
    rw [cos_six_mul_eq]; nlinarith
  exact ⟨hx1.le, h2lo, h3lo, h4lo, h5lo, h6lo⟩

lemma arctan_k_bounds :
    arctan (3910 / 10000 : ℝ) ≤ 3800 / 10000 ∧
    arctan (6915 / 10000 : ℝ) ≤ 6060 / 10000 ∧
    arctan (8330 / 10000 : ℝ) ≤ 6950 / 10000 ∧
    arctan (7830 / 10000 : ℝ) ≤ 6650 / 10000 ∧
    arctan (5530 / 10000 : ℝ) ≤ 5060 / 10000 ∧
    arctan (1960 / 10000 : ℝ) ≤ 1950 / 10000 := by
  have hpi : (314 / 100 : ℝ) < π := by linarith [pi_gt_d2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply arctan_le_of_taylor (by norm_num) (by norm_num) (by linarith); norm_num)

/-! ## Part 2: Hyperboloid model, Klein disk, Lorentz boost, hyperbolic angle -/

structure Vec3 where
  x : ℝ
  y : ℝ
  t : ℝ

lemma Vec3.ext {u v : Vec3} (hx : u.x = v.x) (hy : u.y = v.y) (ht : u.t = v.t) : u = v := by
  cases u; cases v; simp_all

def mink (u v : Vec3) : ℝ := u.t * v.t - u.x * v.x - u.y * v.y

def det3 (u v w : Vec3) : ℝ :=
  u.t * (v.x * w.y - v.y * w.x) - u.x * (v.t * w.y - v.y * w.t) +
    u.y * (v.t * w.x - v.x * w.t)

def isHPoint (p : Vec3) : Prop := 0 < p.t ∧ p.t ^ 2 - p.x ^ 2 - p.y ^ 2 = 1

lemma isHPoint_t_ge_one {p : Vec3} (hp : isHPoint p) : 1 ≤ p.t := by
  nlinarith [hp.1, hp.2, sq_nonneg p.x, sq_nonneg p.y]

lemma mink_comm (u v : Vec3) : mink u v = mink v u := by
  dsimp [mink]; ring

lemma mink_self {u : Vec3} (hu : isHPoint u) : mink u u = 1 := by
  dsimp [mink]; linear_combination hu.2

lemma mink_ge_one {u v : Vec3} (hu : isHPoint u) (hv : isHPoint v) : 1 ≤ mink u v := by
  have h1 : (u.t * v.t) ^ 2 = (1 + u.x ^ 2 + u.y ^ 2) * (1 + v.x ^ 2 + v.y ^ 2) := by
    have hu2 : u.t ^ 2 = 1 + u.x ^ 2 + u.y ^ 2 := by linarith [hu.2]
    have hv2 : v.t ^ 2 = 1 + v.x ^ 2 + v.y ^ 2 := by linarith [hv.2]
    calc (u.t * v.t) ^ 2 = u.t ^ 2 * v.t ^ 2 := by ring
      _ = _ := by rw [hu2, hv2]
  have h2 : (1 + u.x * v.x + u.y * v.y) ^ 2 ≤ (u.t * v.t) ^ 2 := by
    rw [h1]
    nlinarith [sq_nonneg (u.x - v.x), sq_nonneg (u.y - v.y), sq_nonneg (u.x * v.y - u.y * v.x)]
  have h3 : 1 + u.x * v.x + u.y * v.y ≤ u.t * v.t := by
    nlinarith [mul_pos hu.1 hv.1]
  dsimp [mink]; linarith

lemma mink_eq_one_iff {u v : Vec3} (hu : isHPoint u) (hv : isHPoint v) :
    mink u v = 1 ↔ u = v := by
  constructor
  · intro h
    have h1 : (u.t * v.t) ^ 2 = (1 + u.x ^ 2 + u.y ^ 2) * (1 + v.x ^ 2 + v.y ^ 2) := by
      have hu2 : u.t ^ 2 = 1 + u.x ^ 2 + u.y ^ 2 := by linarith [hu.2]
      have hv2 : v.t ^ 2 = 1 + v.x ^ 2 + v.y ^ 2 := by linarith [hv.2]
      calc (u.t * v.t) ^ 2 = u.t ^ 2 * v.t ^ 2 := by ring
        _ = _ := by rw [hu2, hv2]
    have h2 : u.t * v.t = 1 + u.x * v.x + u.y * v.y := by dsimp [mink] at h; linarith
    have h3 : (u.x - v.x) ^ 2 + (u.y - v.y) ^ 2 + (u.x * v.y - u.y * v.x) ^ 2 = 0 := by
      nlinarith [h1, h2]
    have hs1 : 0 ≤ (u.x - v.x) ^ 2 := sq_nonneg _
    have hs2 : 0 ≤ (u.y - v.y) ^ 2 := sq_nonneg _
    have hs3 : 0 ≤ (u.x * v.y - u.y * v.x) ^ 2 := sq_nonneg _
    have hx : u.x = v.x := by nlinarith [h3, hs1, hs2, hs3]
    have hy : u.y = v.y := by nlinarith [h3, hs1, hs2, hs3]
    have ht : u.t = v.t := by nlinarith [hu.1, hv.1, hu.2, hv.2, hx, hy]
    exact Vec3.ext hx hy ht
  · rintro rfl; exact mink_self hu

noncomputable def fromDisk (p : Disk) : Vec3 :=
  let r2 := p.val.1 ^ 2 + p.val.2 ^ 2
  ⟨2 * p.val.1 / (1 - r2), 2 * p.val.2 / (1 - r2), (1 + r2) / (1 - r2)⟩

lemma isHPoint_fromDisk (p : Disk) : isHPoint (fromDisk p) := by
  obtain ⟨⟨x, y⟩, hp⟩ := p
  change x ^ 2 + y ^ 2 < 1 at hp
  have hden : 0 < 1 - (x ^ 2 + y ^ 2) := by linarith
  refine ⟨div_pos (by nlinarith [sq_nonneg x, sq_nonneg y]) hden, ?_⟩
  dsimp [fromDisk]
  field_simp [hden.ne']
  ring

lemma hyperbolicDistance_fromDisk (p q : Disk) :
    hyperbolicDistance p q = arcosh (mink (fromDisk p) (fromDisk q)) := by
  obtain ⟨⟨x, y⟩, hp⟩ := p
  obtain ⟨⟨u, v⟩, hq⟩ := q
  change x ^ 2 + y ^ 2 < 1 at hp
  change u ^ 2 + v ^ 2 < 1 at hq
  have h1 : 1 - (x ^ 2 + y ^ 2) ≠ 0 := by linarith
  have h2 : 1 - (u ^ 2 + v ^ 2) ≠ 0 := by linarith
  have h1' : 1 - x ^ 2 - y ^ 2 ≠ 0 := by linarith
  have h2' : 1 - u ^ 2 - v ^ 2 ≠ 0 := by linarith
  dsimp [hyperbolicDistance, fromDisk, mink]
  congr 1
  field_simp [h1, h2, h1', h2']
  ring

noncomputable def klein (u : Vec3) : ℝ × ℝ := (u.x / u.t, u.y / u.t)
noncomputable def liftZ (u : Vec3) : ℝ := -1 / u.t

def orient (a b c : ℝ × ℝ) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

lemma orient_klein {u v w : Vec3} (hu : isHPoint u) (hv : isHPoint v) (hw : isHPoint w) :
    orient (klein u) (klein v) (klein w) = det3 u v w / (u.t * v.t * w.t) := by
  dsimp [orient, klein, det3]
  have h1 : u.t ≠ 0 := hu.1.ne'
  have h2 : v.t ≠ 0 := hv.1.ne'
  have h3 : w.t ≠ 0 := hw.1.ne'
  field_simp [h1, h2, h3]
  ring

lemma klein_norm_sq_lt_one {u : Vec3} (hu : isHPoint u) :
    (klein u).1 ^ 2 + (klein u).2 ^ 2 < 1 := by
  dsimp [klein]
  have ht : 0 < u.t := hu.1
  rw [div_pow, div_pow, ← add_div, div_lt_one (sq_pos_of_pos ht)]
  linarith [hu.2]

lemma liftZ_eq_neg_sqrt {u : Vec3} (hu : isHPoint u) :
    liftZ u = -sqrt (1 - (klein u).1 ^ 2 - (klein u).2 ^ 2) := by
  dsimp [liftZ, klein]
  have ht : 0 < u.t := hu.1
  have hsq : 1 - (u.x / u.t) ^ 2 - (u.y / u.t) ^ 2 = (1 / u.t) ^ 2 := by
    field_simp [ht.ne']
    linarith [hu.2]
  rw [hsq, sqrt_sq (by positivity)]
  ring

/-- Lorentz boost sending u to (0, 0, 1). -/
noncomputable def boost (u v : Vec3) : Vec3 :=
  let k := (u.x * v.x + u.y * v.y) / (u.t + 1) - v.t
  ⟨v.x + u.x * k, v.y + u.y * k, u.t * v.t - u.x * v.x - u.y * v.y⟩

lemma boost_self {u : Vec3} (hu : isHPoint u) : boost u u = ⟨0, 0, 1⟩ := by
  have ht1 : u.t + 1 ≠ 0 := by linarith [hu.1]
  apply Vec3.ext
  · dsimp [boost]; field_simp [ht1]; linear_combination -u.x * hu.2
  · dsimp [boost]; field_simp [ht1]; linear_combination -u.y * hu.2
  · dsimp [boost]; linear_combination hu.2

lemma mink_boost {u : Vec3} (hu : isHPoint u) (v w : Vec3) :
    mink (boost u v) (boost u w) = mink v w := by
  have ht1 : u.t + 1 ≠ 0 := by linarith [hu.1]
  dsimp [mink, boost]
  field_simp [ht1]
  linear_combination
    (v.t * w.t * (u.t + 1) ^ 2 + (u.x * v.x + u.y * v.y) * (u.x * w.x + u.y * w.y) -
      (u.t + 1) * (v.t * (u.x * w.x + u.y * w.y) + w.t * (u.x * v.x + u.y * v.y))) * hu.2

lemma isHPoint_boost {u v : Vec3} (hu : isHPoint u) (hv : isHPoint v) :
    isHPoint (boost u v) := by
  refine ⟨?_, ?_⟩
  · change 0 < mink u v
    linarith [mink_ge_one hu hv]
  · have hm := mink_boost hu v v
    dsimp [mink] at hm
    linear_combination hm + hv.2

lemma det3_boost {u : Vec3} (hu : isHPoint u) (a b c : Vec3) :
    det3 (boost u a) (boost u b) (boost u c) = det3 a b c := by
  have ht1 : u.t + 1 ≠ 0 := by linarith [hu.1]
  dsimp [det3, boost]
  field_simp [ht1]
  linear_combination
    ((u.t + 1) * (a.t * (b.x * c.y - b.y * c.x) - a.x * (b.t * c.y - b.y * c.t) +
      a.y * (b.t * c.x - b.x * c.t))) * hu.2

/-- Tangent direction from u toward v in C via boost. -/
noncomputable def hDir (u v : Vec3) : ℂ := ⟨(boost u v).x, (boost u v).y⟩

lemma hDir_normSq {u v : Vec3} (hu : isHPoint u) (hv : isHPoint v) :
    Complex.normSq (hDir u v) = mink u v ^ 2 - 1 := by
  have hb := isHPoint_boost hu hv
  have ht : (boost u v).t = mink u v := rfl
  rw [Complex.normSq_apply]
  change (boost u v).x * (boost u v).x + (boost u v).y * (boost u v).y = mink u v ^ 2 - 1
  have h2 := hb.2
  rw [ht] at h2
  linear_combination -h2

lemma hDir_ne_zero {u v : Vec3} (hu : isHPoint u) (hv : isHPoint v) (hne : u ≠ v) :
    hDir u v ≠ 0 := by
  intro h0
  have hns : Complex.normSq (hDir u v) = 0 := by simp [h0]
  rw [hDir_normSq hu hv] at hns
  have hge : 1 ≤ mink u v := mink_ge_one hu hv
  have heq : mink u v = 1 := by nlinarith
  exact hne ((mink_eq_one_iff hu hv).mp heq)

noncomputable def hAngle (u v w : Vec3) : ℝ := |(hDir u w / hDir u v).arg|

lemma hAngle_nonneg (u v w : Vec3) : 0 ≤ hAngle u v w := abs_nonneg _

lemma hAngle_le_pi (u v w : Vec3) : hAngle u v w ≤ π := by
  dsimp [hAngle]
  exact abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩

lemma cos_hAngle {u v w : Vec3} (hu : isHPoint u) (hv : isHPoint v) (hw : isHPoint w)
    (huv : u ≠ v) (huw : u ≠ w) :
    cos (hAngle u v w) =
      (mink u v * mink u w - mink v w) /
        (sqrt (mink u v ^ 2 - 1) * sqrt (mink u w ^ 2 - 1)) := by
  dsimp [hAngle]
  rw [cos_abs]
  have hz1 : hDir u v ≠ 0 := hDir_ne_zero hu hv huv
  have hz2 : hDir u w ≠ 0 := hDir_ne_zero hu hw huw
  have hq : hDir u w / hDir u v ≠ 0 := div_ne_zero hz2 hz1
  rw [Complex.cos_arg hq, norm_div]
  have hre : (hDir u w / hDir u v).re =
      ((boost u v).x * (boost u w).x + (boost u v).y * (boost u w).y) /
        Complex.normSq (hDir u v) := by
    rw [Complex.div_re]
    dsimp [hDir]
    ring
  have hdot : (boost u v).x * (boost u w).x + (boost u v).y * (boost u w).y =
      mink u v * mink u w - mink v w := by
    have hm := mink_boost hu v w
    dsimp [mink] at hm ⊢
    have htv : (boost u v).t = u.t * v.t - u.x * v.x - u.y * v.y := rfl
    have htw : (boost u w).t = u.t * w.t - u.x * w.x - u.y * w.y := rfl
    rw [htv, htw] at hm
    linarith
  have hn1 : ‖hDir u v‖ = sqrt (mink u v ^ 2 - 1) := by
    rw [Complex.norm_def, hDir_normSq hu hv]
  have hn2 : ‖hDir u w‖ = sqrt (mink u w ^ 2 - 1) := by
    rw [Complex.norm_def, hDir_normSq hu hw]
  have hns1 : Complex.normSq (hDir u v) = sqrt (mink u v ^ 2 - 1) ^ 2 := by
    rw [hDir_normSq hu hv, sq_sqrt (by nlinarith [mink_ge_one hu hv])]
  have hs1 : sqrt (mink u v ^ 2 - 1) ≠ 0 := by
    rw [← hn1]; exact norm_ne_zero_iff.mpr hz1
  have hs2 : sqrt (mink u w ^ 2 - 1) ≠ 0 := by
    rw [← hn2]; exact norm_ne_zero_iff.mpr hz2
  rw [hre, hdot, hn1, hn2, hns1]
  field_simp [hs1, hs2]

/-! ## Part 3: Hyperbolic right-triangle area function T(h, psi) and concavity -/

noncomputable def T (h ψ : ℝ) : ℝ := π / 2 - ψ - arccos (cosh h * sin ψ)

lemma T_zero (h : ℝ) : T h 0 = 0 := by
  dsimp [T]
  rw [sin_zero, mul_zero, arccos_zero]
  ring

lemma T_neg (h ψ : ℝ) : T h (-ψ) = -T h ψ := by
  dsimp [T]
  rw [sin_neg, mul_neg, arccos_neg]
  ring

lemma hasDerivAt_T {h ψ : ℝ} (h1 : -1 < cosh h * sin ψ) (h2 : cosh h * sin ψ < 1) :
    HasDerivAt (T h)
      (cosh h * cos ψ / sqrt (1 - (cosh h * sin ψ) ^ 2) - 1) ψ := by
  have hd1 : HasDerivAt (fun t => cosh h * sin t) (cosh h * cos ψ) ψ :=
    (hasDerivAt_sin ψ).const_mul (cosh h)
  have hd2 : HasDerivAt (arccos ∘ fun t => cosh h * sin t)
      (-(1 / sqrt (1 - (cosh h * sin ψ) ^ 2)) * (cosh h * cos ψ)) ψ :=
    HasDerivAt.comp ψ (hasDerivAt_arccos h1.ne' h2.ne) hd1
  have hd3 : HasDerivAt (fun t => π / 2 - t) (-1) ψ := by
    simpa using (hasDerivAt_id ψ).const_sub (π / 2)
  have hd4 := hd3.sub hd2
  have heq : -1 - -(1 / sqrt (1 - (cosh h * sin ψ) ^ 2)) * (cosh h * cos ψ) =
      cosh h * cos ψ / sqrt (1 - (cosh h * sin ψ) ^ 2) - 1 := by ring
  rw [← heq]
  exact hd4

lemma cosh_half_sq (x : ℝ) : cosh (x / 2) ^ 2 = (1 + cosh x) / 2 := by
  have h1 : cosh x = cosh (2 * (x / 2)) := congrArg cosh (by ring)
  rw [h1, cosh_two_mul]
  linarith [cosh_sq_sub_sinh_sq (x / 2)]

lemma sin_half_sq (x : ℝ) : sin (x / 2) ^ 2 = (1 - cos x) / 2 := by
  have h1 : cos x = cos (2 * (x / 2)) := congrArg cos (by ring)
  rw [h1, cos_two_mul]
  linarith [sin_sq_add_cos_sq (x / 2)]

lemma cos_half_sq (x : ℝ) : cos (x / 2) ^ 2 = (1 + cos x) / 2 := by
  have h1 : cos x = cos (2 * (x / 2)) := congrArg cos (by ring)
  rw [h1, cos_two_mul]
  ring

lemma cosh_half_mul_sin_half_alpha (d : ℝ) :
    cosh (d / 2) * sin (alpha d / 2) = 1 / 2 := by
  have ha0 : 0 < alpha d := alpha_pos d
  have haπ : alpha d < π := by
    dsimp [alpha]
    exact arccos_lt_pi.mpr (by linarith [div_nonneg (cosh_pos d).le (by positivity : (0 : ℝ) ≤ 1 + cosh d)])
  have hsin_nn : 0 ≤ sin (alpha d / 2) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hcos_alpha : cos (alpha d) = cosh d / (1 + cosh d) := by
    dsimp [alpha]
    exact cos_arccos
      (by linarith [div_nonneg (cosh_pos d).le (by positivity : (0 : ℝ) ≤ 1 + cosh d)])
      ((div_le_one (by positivity)).2 (by linarith))
  have hsq : (cosh (d / 2) * sin (alpha d / 2)) ^ 2 = (1 / 2 : ℝ) ^ 2 := by
    rw [mul_pow, cosh_half_sq, sin_half_sq, hcos_alpha]
    have hden : 1 + cosh d ≠ 0 := by positivity
    field_simp [hden]
    ring
  have hnn : 0 ≤ cosh (d / 2) * sin (alpha d / 2) := mul_nonneg (cosh_pos _).le hsin_nn
  nlinarith

lemma T_eq_area_at_half_alpha (d : ℝ) :
    T (d / 2) (alpha d / 2) = areaConst d * (alpha d / 2) := by
  have ha0 : 0 < alpha d := alpha_pos d
  dsimp [T, areaConst]
  rw [cosh_half_mul_sin_half_alpha d, show (1 / 2 : ℝ) = cos (π / 3) by rw [cos_pi_div_three],
    arccos_cos (by positivity) (by linarith [pi_pos])]
  field_simp [ha0.ne']
  ring

lemma cR0_gt_one {d : ℝ} (hd : 0 < d) : 1 < cR0 d := by
  dsimp [cR0]
  rw [lt_sqrt (by norm_num)]
  linarith [one_lt_cosh_of_pos hd]

lemma cR0_sq (d : ℝ) : cR0 d ^ 2 = (1 + 2 * cosh d) / 3 :=
  sq_sqrt (by positivity)

lemma deriv_T_at_half_alpha (d : ℝ) :
    cosh (d / 2) * cos (alpha d / 2) / sqrt (1 - (cosh (d / 2) * sin (alpha d / 2)) ^ 2) =
      cR0 d := by
  have ha0 : 0 < alpha d := alpha_pos d
  have haπ : alpha d < π := by
    dsimp [alpha]
    exact arccos_lt_pi.mpr (by linarith [div_nonneg (cosh_pos d).le (by positivity : (0 : ℝ) ≤ 1 + cosh d)])
  have hcos_nn : 0 ≤ cos (alpha d / 2) :=
    cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hcs := cosh_half_mul_sin_half_alpha d
  rw [hcs]
  have hnum_nn : 0 ≤ cosh (d / 2) * cos (alpha d / 2) := mul_nonneg (cosh_pos _).le hcos_nn
  have hden_pos : 0 < sqrt (1 - (1 / 2 : ℝ) ^ 2) := sqrt_pos.mpr (by norm_num)
  have hsq : (cosh (d / 2) * cos (alpha d / 2) / sqrt (1 - (1 / 2 : ℝ) ^ 2)) ^ 2 = cR0 d ^ 2 := by
    rw [div_pow, mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 - (1 / 2) ^ 2), cR0_sq]
    have hcos_alpha : cos (alpha d) = cosh d / (1 + cosh d) := by
      dsimp [alpha]
      exact cos_arccos
        (by linarith [div_nonneg (cosh_pos d).le (by positivity : (0 : ℝ) ≤ 1 + cosh d)])
        ((div_le_one (by positivity)).2 (by linarith))
    rw [cosh_half_sq, cos_half_sq, hcos_alpha]
    have hden : 1 + cosh d ≠ 0 := by positivity
    field_simp [hden]
    ring
  have hcR0_nn : 0 ≤ cR0 d := sqrt_nonneg _
  nlinarith [div_nonneg hnum_nn hden_pos.le]

lemma deriv_T_mono {h t₁ t₂ : ℝ} (hh : 0 < h) (ht₁ : 0 ≤ t₁) (hle : t₁ ≤ t₂)
    (ht₂ : t₂ < π / 2) (hb₂ : cosh h * sin t₂ < 1) :
    cosh h * cos t₁ / sqrt (1 - (cosh h * sin t₁) ^ 2) ≤
      cosh h * cos t₂ / sqrt (1 - (cosh h * sin t₂) ^ 2) := by
  have hsin₁_nn : 0 ≤ sin t₁ := sin_nonneg_of_nonneg_of_le_pi ht₁ (by linarith [pi_pos])
  have hsin_le : sin t₁ ≤ sin t₂ :=
    strictMonoOn_sin.monotoneOn ⟨by linarith [pi_pos], by linarith⟩
      ⟨by linarith [pi_pos], by linarith⟩ hle
  have hsin₁_lt : cosh h * sin t₁ < 1 := by
    have := mul_le_mul_of_nonneg_left hsin_le (cosh_pos h).le
    linarith
  have hd1 : 0 < 1 - (cosh h * sin t₁) ^ 2 := by
    have : 0 ≤ cosh h * sin t₁ := mul_nonneg (cosh_pos h).le hsin₁_nn
    nlinarith
  have hd2 : 0 < 1 - (cosh h * sin t₂) ^ 2 := by
    have : 0 ≤ cosh h * sin t₂ := mul_nonneg (cosh_pos h).le (hsin₁_nn.trans hsin_le)
    nlinarith
  have hcos₁ : 0 ≤ cos t₁ := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hcos₂ : 0 ≤ cos t₂ := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hq₁ : 0 ≤ cosh h * cos t₁ / sqrt (1 - (cosh h * sin t₁) ^ 2) := by positivity
  have hq₂ : 0 ≤ cosh h * cos t₂ / sqrt (1 - (cosh h * sin t₂) ^ 2) := by positivity
  apply (sq_le_sq₀ hq₁ hq₂).mp
  rw [div_pow, div_pow, sq_sqrt hd1.le, sq_sqrt hd2.le,
    div_le_div_iff₀ hd1 hd2, mul_pow, mul_pow, mul_pow, mul_pow]
  have hsc₁ : cos t₁ ^ 2 = 1 - sin t₁ ^ 2 := by linarith [sin_sq_add_cos_sq t₁]
  have hsc₂ : cos t₂ ^ 2 = 1 - sin t₂ ^ 2 := by linarith [sin_sq_add_cos_sq t₂]
  rw [hsc₁, hsc₂]
  have hch1 : 1 < cosh h := one_lt_cosh_of_pos hh
  have hsq_sin : sin t₁ ^ 2 ≤ sin t₂ ^ 2 := (sq_le_sq₀ hsin₁_nn (hsin₁_nn.trans hsin_le)).2 hsin_le
  have hdiff : cosh h ^ 2 * (1 - sin t₂ ^ 2) * (1 - cosh h ^ 2 * sin t₁ ^ 2) -
      cosh h ^ 2 * (1 - sin t₁ ^ 2) * (1 - cosh h ^ 2 * sin t₂ ^ 2) =
      cosh h ^ 2 * (cosh h ^ 2 - 1) * (sin t₂ ^ 2 - sin t₁ ^ 2) := by ring
  have hnn : 0 ≤ cosh h ^ 2 * (cosh h ^ 2 - 1) * (sin t₂ ^ 2 - sin t₁ ^ 2) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (by nlinarith only [hch1])) (by linarith)
  linarith

lemma areaConst_le_cR0_sub_one {d : ℝ} (hd : 0 < d) :
    areaConst d ≤ cR0 d - 1 := by
  have ha0 : 0 < alpha d := alpha_pos d
  have haπ : alpha d < π := by
    dsimp [alpha]
    exact arccos_lt_pi.mpr (by linarith [div_nonneg (cosh_pos d).le (by positivity : (0 : ℝ) ≤ 1 + cosh d)])
  have hcs := cosh_half_mul_sin_half_alpha d
  have h_diff : ∀ t ∈ Icc (0 : ℝ) (alpha d / 2),
      HasDerivAt (T (d / 2))
        (cosh (d / 2) * cos t / sqrt (1 - (cosh (d / 2) * sin t) ^ 2) - 1) t := by
    intro t ht
    have ht1 : 0 ≤ t := ht.1
    have ht2 : t ≤ alpha d / 2 := ht.2
    have hs_nn : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht1 (by linarith)
    have hs_le : sin t ≤ sin (alpha d / 2) :=
      strictMonoOn_sin.monotoneOn ⟨by linarith [pi_pos], by linarith⟩
        ⟨by linarith [pi_pos], by linarith⟩ ht2
    have hprod_nn : 0 ≤ cosh (d / 2) * sin t := mul_nonneg (cosh_pos _).le hs_nn
    have hprod_le : cosh (d / 2) * sin t ≤ 1 / 2 := by
      calc cosh (d / 2) * sin t ≤ cosh (d / 2) * sin (alpha d / 2) :=
            mul_le_mul_of_nonneg_left hs_le (cosh_pos _).le
        _ = 1 / 2 := hcs
    exact hasDerivAt_T (by linarith) (by linarith)
  have hcont : ContinuousOn (T (d / 2)) (Icc 0 (alpha d / 2)) :=
    fun t ht => (h_diff t ht).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope (T (d / 2))
    (fun t => cosh (d / 2) * cos t / sqrt (1 - (cosh (d / 2) * sin t) ^ 2) - 1)
    (by linarith : (0 : ℝ) < alpha d / 2) hcont (fun t ht => h_diff t (Ioo_subset_Icc_self ht))
  rw [T_zero, sub_zero, sub_zero, T_eq_area_at_half_alpha d,
    mul_div_cancel_right₀ _ (by linarith : alpha d / 2 ≠ 0)] at hmv
  rw [← hmv, ← deriv_T_at_half_alpha d]
  have hmono := deriv_T_mono (by linarith : 0 < d / 2) hξ.1.le hξ.2.le (by linarith) (by linarith)
  linarith

noncomputable def A_R0 (d ψ : ℝ) : ℝ := arctan (cR0 d * tan ψ) - ψ

lemma hasDerivAt_A_R0 {d ψ : ℝ} (hcos : cos ψ ≠ 0) :
    HasDerivAt (A_R0 d) (cR0 d / (cos ψ ^ 2 + cR0 d ^ 2 * sin ψ ^ 2) - 1) ψ := by
  have htan : HasDerivAt tan (1 / cos ψ ^ 2) ψ := hasDerivAt_tan hcos
  have hmul : HasDerivAt (fun t => cR0 d * tan t) (cR0 d * (1 / cos ψ ^ 2)) ψ :=
    htan.const_mul (cR0 d)
  have harc : HasDerivAt (fun t => arctan (cR0 d * tan t))
      (1 / (1 + (cR0 d * tan ψ) ^ 2) * (cR0 d * (1 / cos ψ ^ 2))) ψ :=
    (hasDerivAt_arctan _).comp ψ hmul
  have hsub := harc.sub (hasDerivAt_id ψ)
  have heq : 1 / (1 + (cR0 d * tan ψ) ^ 2) * (cR0 d * (1 / cos ψ ^ 2)) - 1 =
      cR0 d / (cos ψ ^ 2 + cR0 d ^ 2 * sin ψ ^ 2) - 1 := by
    rw [tan_eq_sin_div_cos]
    have hpos : 0 < cos ψ ^ 2 + cR0 d ^ 2 * sin ψ ^ 2 := by
      have h1 : 0 < cos ψ ^ 2 := sq_pos_of_ne_zero hcos
      have h2 : 0 ≤ cR0 d ^ 2 * sin ψ ^ 2 := by positivity
      linarith
    field_simp [hcos, hpos.ne']
  rw [← heq]
  exact hsub

lemma A_R0_concave {d : ℝ} (hd : 0 < d) :
    ConcaveOn ℝ (Ico 0 (π / 2)) (A_R0 d) := by
  have hdiff : ∀ x ∈ Ico (0 : ℝ) (π / 2),
      HasDerivAt (A_R0 d) (cR0 d / (cos x ^ 2 + cR0 d ^ 2 * sin x ^ 2) - 1) x := by
    intro x hx
    exact hasDerivAt_A_R0 (cos_pos_of_mem_Ioo ⟨by linarith [hx.1, pi_pos], hx.2⟩).ne'
  apply AntitoneOn.concaveOn_of_deriv (convex_Ico 0 (π / 2))
  · exact fun x hx => (hdiff x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (hdiff x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    have hx' := interior_subset hx
    have hy' := interior_subset hy
    rw [(hdiff x hx').deriv, (hdiff y hy').deriv]
    have hsinx : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx'.1 (by linarith [hx'.2, pi_pos])
    have hsiny : 0 ≤ sin y := sin_nonneg_of_nonneg_of_le_pi hy'.1 (by linarith [hy'.2, pi_pos])
    have hsin : sin x ≤ sin y :=
      strictMonoOn_sin.monotoneOn ⟨by linarith [hx'.1, pi_pos], hx'.2.le⟩
        ⟨by linarith [hy'.1, pi_pos], hy'.2.le⟩ hxy
    have hsq : sin x ^ 2 ≤ sin y ^ 2 := (sq_le_sq₀ hsinx hsiny).2 hsin
    have hc1 : 1 < cR0 d ^ 2 := by
      have := cR0_gt_one hd
      nlinarith
    have hdenx : cos x ^ 2 + cR0 d ^ 2 * sin x ^ 2 = 1 + (cR0 d ^ 2 - 1) * sin x ^ 2 := by
      linarith [sin_sq_add_cos_sq x]
    have hdeny : cos y ^ 2 + cR0 d ^ 2 * sin y ^ 2 = 1 + (cR0 d ^ 2 - 1) * sin y ^ 2 := by
      linarith [sin_sq_add_cos_sq y]
    rw [hdenx, hdeny]
    have hdx_pos : 0 < 1 + (cR0 d ^ 2 - 1) * sin x ^ 2 := by nlinarith [sq_nonneg (sin x)]
    have hle_den : 1 + (cR0 d ^ 2 - 1) * sin x ^ 2 ≤ 1 + (cR0 d ^ 2 - 1) * sin y ^ 2 := by
      nlinarith
    have hdiv := div_le_div_of_nonneg_left (show 0 ≤ cR0 d from sqrt_nonneg _) hdx_pos hle_den
    linarith

lemma A_R0_at_half_alpha (d : ℝ) :
    A_R0 d (alpha d / 2) = areaConst d * (alpha d / 2) := by
  have ha0 : 0 < alpha d := alpha_pos d
  have haπ : alpha d < π := by
    dsimp [alpha]
    exact arccos_lt_pi.mpr (by linarith [div_nonneg (cosh_pos d).le (by positivity : (0 : ℝ) ≤ 1 + cosh d)])
  have hcos_pos : 0 < cos (alpha d / 2) :=
    cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcs := cosh_half_mul_sin_half_alpha d
  have hderiv := deriv_T_at_half_alpha d
  have htan_eq : cR0 d * tan (alpha d / 2) = 1 / sqrt 3 := by
    rw [← hderiv, hcs, tan_eq_sin_div_cos]
    have hsq3 : sqrt (1 - (1 / 2 : ℝ) ^ 2) = sqrt 3 / 2 := by
      rw [show (1 - (1 / 2 : ℝ) ^ 2) = 3 / 4 by norm_num, sqrt_div (by norm_num),
        show sqrt (4 : ℝ) = 2 by norm_num]
    rw [hsq3]
    have h3 : sqrt 3 ≠ 0 := (sqrt_pos.mpr (by norm_num)).ne'
    have hch : cosh (d / 2) * sin (alpha d / 2) = 1 / 2 := hcs
    field_simp [hcos_pos.ne', h3]
    linarith
  dsimp [A_R0, areaConst]
  rw [htan_eq, show (1 / sqrt 3 : ℝ) = tan (π / 6) by rw [tan_pi_div_six],
    arctan_tan (by linarith [pi_pos]) (by linarith [pi_pos])]
  field_simp [ha0.ne']
  ring

lemma A_R0_ge_areaConst {d ψ : ℝ} (hd : 0 < d) (hψ0 : 0 ≤ ψ) (hψa : ψ ≤ alpha d / 2) :
    areaConst d * ψ ≤ A_R0 d ψ := by
  have ha0 : 0 < alpha d := alpha_pos d
  have haπ : alpha d < π := by
    dsimp [alpha]
    exact arccos_lt_pi.mpr (by linarith [div_nonneg (cosh_pos d).le (by positivity : (0 : ℝ) ≤ 1 + cosh d)])
  have hconc := A_R0_concave hd
  let t : ℝ := ψ / (alpha d / 2)
  have ht0 : 0 ≤ t := div_nonneg hψ0 (by linarith)
  have ht1 : t ≤ 1 := (div_le_one (by linarith)).2 hψa
  have h0_mem : (0 : ℝ) ∈ Ico 0 (π / 2) := ⟨le_rfl, by positivity⟩
  have ha_mem : alpha d / 2 ∈ Ico 0 (π / 2) := ⟨by linarith, by linarith⟩
  have hcomb := hconc.2 h0_mem ha_mem (by linarith : 0 ≤ 1 - t) ht0 (by ring : (1 - t) + t = 1)
  have hpt : (1 - t) • (0 : ℝ) + t • (alpha d / 2) = ψ := by
    simp only [smul_eq_mul, mul_zero, zero_add]
    dsimp [t]
    exact div_mul_cancel₀ ψ (by linarith)
  have hA0 : A_R0 d 0 = 0 := by dsimp [A_R0]; simp
  rw [hpt, smul_eq_mul, smul_eq_mul, hA0, mul_zero, zero_add, A_R0_at_half_alpha d] at hcomb
  calc areaConst d * ψ = t * (areaConst d * (alpha d / 2)) := by
        dsimp [t]; field_simp [ha0.ne']
    _ ≤ A_R0 d ψ := hcomb

lemma T_sub_ge_areaConst {d h φ ψ : ℝ} (hd : 0 < d) (hh : 0 < h)
    (hφ0 : 0 ≤ φ) (hle : φ ≤ ψ) (hψπ : ψ < π / 2) (hb : cosh h * sin ψ < 1)
    (hR : cR0 d ≤ cosh h * cos φ / sqrt (1 - (cosh h * sin φ) ^ 2)) :
    areaConst d * (ψ - φ) ≤ T h ψ - T h φ := by
  by_cases heq : φ = ψ
  · subst heq; simp
  have hlt : φ < ψ := lt_of_le_of_ne hle heq
  have h_diff : ∀ t ∈ Icc φ ψ,
      HasDerivAt (T h) (cosh h * cos t / sqrt (1 - (cosh h * sin t) ^ 2) - 1) t := by
    intro t ht
    have hs_nn : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi (hφ0.trans ht.1) (by linarith [ht.2, pi_pos])
    have hs_le : sin t ≤ sin ψ :=
      strictMonoOn_sin.monotoneOn ⟨by linarith [hφ0, ht.1, pi_pos], by linarith [ht.2]⟩
        ⟨by linarith [hφ0, hlt, pi_pos], hψπ.le⟩ ht.2
    have hprod_nn : 0 ≤ cosh h * sin t := mul_nonneg (cosh_pos h).le hs_nn
    have hprod_lt : cosh h * sin t < 1 :=
      (mul_le_mul_of_nonneg_left hs_le (cosh_pos h).le).trans_lt hb
    exact hasDerivAt_T (by linarith) hprod_lt
  have hcont : ContinuousOn (T h) (Icc φ ψ) :=
    fun t ht => (h_diff t ht).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope (T h)
    (fun t => cosh h * cos t / sqrt (1 - (cosh h * sin t) ^ 2) - 1)
    hlt hcont (fun t ht => h_diff t (Ioo_subset_Icc_self ht))
  have hmono := deriv_T_mono hh hφ0 hξ.1.le (hξ.2.trans hψπ)
    ((mul_le_mul_of_nonneg_left (strictMonoOn_sin.monotoneOn
      ⟨by linarith [hφ0, hξ.1, pi_pos], (hξ.2.trans hψπ).le⟩
      ⟨by linarith [hφ0, hlt, pi_pos], hψπ.le⟩ hξ.2.le) (cosh_pos h).le).trans_lt hb)
  have hC := areaConst_le_cR0_sub_one hd
  have hslope : areaConst d ≤ (T h ψ - T h φ) / (ψ - φ) := by
    rw [← hmv]; linarith
  exact (le_div_iff₀ (sub_pos.mpr hlt)).1 hslope

lemma T_ge_areaConst {d h ψ : ℝ} (hd : 0 < d) (hh : d / 2 ≤ h)
    (hψ0 : 0 ≤ ψ) (hψπ : ψ < π / 2) (hb : cosh h * sin ψ < 1)
    (hR : cR0 d ≤ cosh h * cos ψ / sqrt (1 - (cosh h * sin ψ) ^ 2)) :
    areaConst d * ψ ≤ T h ψ := by
  have hh_pos : 0 < h := by linarith
  by_cases hch : cR0 d ≤ cosh h
  · have h := T_sub_ge_areaConst hd hh_pos le_rfl hψ0 hψπ hb (by simpa using hch)
    rw [T_zero, sub_zero, sub_zero] at h
    exact h
  · push Not at hch
    have hcR0 : 1 < cR0 d := cR0_gt_one hd
    have hch_pos : 0 < cosh h := cosh_pos h
    have hch_gt1 : 1 < cosh h := one_lt_cosh_of_pos hh_pos
    have hR0sq_gt1 : 1 < cR0 d ^ 2 := by nlinarith only [hcR0]
    have hchsq_gt1 : 1 < cosh h ^ 2 := by nlinarith only [hch_gt1]
    have hchsq_lt : cosh h ^ 2 < cR0 d ^ 2 := by nlinarith only [hch, hch_pos]
    have hden_pos : 0 < cosh h ^ 2 * (cR0 d ^ 2 - 1) :=
      mul_pos (sq_pos_of_pos hch_pos) (by linarith)
    let s2 : ℝ := (cR0 d ^ 2 - cosh h ^ 2) / (cosh h ^ 2 * (cR0 d ^ 2 - 1))
    have hs2_pos : 0 < s2 := div_pos (by linarith) hden_pos
    have hs2_lt_one : s2 < 1 := by
      dsimp [s2]
      rw [div_lt_one hden_pos]
      have hfac : cosh h ^ 2 * (cR0 d ^ 2 - 1) - (cR0 d ^ 2 - cosh h ^ 2) =
          (cosh h ^ 2 - 1) * cR0 d ^ 2 := by ring
      have hpos : 0 < (cosh h ^ 2 - 1) * cR0 d ^ 2 :=
        mul_pos (by linarith) (by positivity)
      linarith
    let ψ0 : ℝ := arcsin (sqrt s2)
    have hsq_pos : 0 < sqrt s2 := sqrt_pos.mpr hs2_pos
    have hsq_lt_one : sqrt s2 < 1 := by
      rw [sqrt_lt' (by norm_num)]; simpa using hs2_lt_one
    have hψ0_pos : 0 < ψ0 := arcsin_pos.mpr hsq_pos
    have hψ0_lt_pi2 : ψ0 < π / 2 := arcsin_lt_pi_div_two.mpr hsq_lt_one
    have hsin0 : sin ψ0 = sqrt s2 := sin_arcsin (by linarith) hsq_lt_one.le
    have hsin0_sq : sin ψ0 ^ 2 = s2 := by rw [hsin0, sq_sqrt hs2_pos.le]
    have hcos0_pos : 0 < cos ψ0 := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hψ0_lt_pi2⟩
    have hcos0_sq : cos ψ0 ^ 2 = 1 - s2 := by linarith [sin_sq_add_cos_sq ψ0, hsin0_sq]
    have hcs0_sq : (cosh h * sin ψ0) ^ 2 = (cR0 d ^ 2 - cosh h ^ 2) / (cR0 d ^ 2 - 1) := by
      rw [mul_pow, hsin0_sq]
      dsimp [s2]
      have hch2 : cosh h ^ 2 ≠ 0 := (sq_pos_of_pos hch_pos).ne'
      field_simp [hch2]
    have hcs0_pos : 0 < cosh h * sin ψ0 := mul_pos hch_pos (hsin0 ▸ hsq_pos)
    have hcs0_lt1 : cosh h * sin ψ0 < 1 := by
      have h1 : (cosh h * sin ψ0) ^ 2 < 1 := by
        rw [hcs0_sq, div_lt_one (by linarith)]
        linarith
      nlinarith only [h1, hcs0_pos]
    have hR0_eq : cosh h * cos ψ0 / sqrt (1 - (cosh h * sin ψ0) ^ 2) = cR0 d := by
      have h1m : 1 - (cosh h * sin ψ0) ^ 2 = (cosh h ^ 2 - 1) / (cR0 d ^ 2 - 1) := by
        rw [hcs0_sq]
        have hd0 : cR0 d ^ 2 - 1 ≠ 0 := by linarith
        field_simp [hd0]; ring
      have h1m_pos : 0 < 1 - (cosh h * sin ψ0) ^ 2 := by
        rw [h1m]; exact div_pos (by linarith) (by linarith)
      have hsq_eq : (cosh h * cos ψ0 / sqrt (1 - (cosh h * sin ψ0) ^ 2)) ^ 2 = cR0 d ^ 2 := by
        rw [div_pow, mul_pow, sq_sqrt h1m_pos.le, hcos0_sq, h1m]
        dsimp [s2]
        have hch2 : cosh h ^ 2 ≠ 0 := (sq_pos_of_pos hch_pos).ne'
        have hd0 : cR0 d ^ 2 - 1 ≠ 0 := by linarith
        have hh1 : cosh h ^ 2 - 1 ≠ 0 := by linarith
        field_simp [hch2, hd0, hh1]
        ring
      have hlhs_nn : 0 ≤ cosh h * cos ψ0 / sqrt (1 - (cosh h * sin ψ0) ^ 2) := by positivity
      nlinarith only [hsq_eq, hlhs_nn, hcR0]
    have hψ0_le_ψ : ψ0 ≤ ψ := by
      by_contra hgt
      push Not at hgt
      have hsin_lt : sin ψ < sin ψ0 :=
        strictMonoOn_sin ⟨by linarith [pi_pos], hψπ.le⟩ ⟨by linarith [pi_pos], hψ0_lt_pi2.le⟩ hgt
      have hsin_nn : 0 ≤ sin ψ := sin_nonneg_of_nonneg_of_le_pi hψ0 (by linarith [pi_pos])
      have h1m_ψ : 0 < 1 - (cosh h * sin ψ) ^ 2 := by
        have : 0 ≤ cosh h * sin ψ := mul_nonneg hch_pos.le hsin_nn
        nlinarith only [this, hb]
      have h1m_0 : 0 < 1 - (cosh h * sin ψ0) ^ 2 := by
        nlinarith only [hcs0_pos, hcs0_lt1]
      have hsq_lt : (cosh h * cos ψ / sqrt (1 - (cosh h * sin ψ) ^ 2)) ^ 2 <
          (cosh h * cos ψ0 / sqrt (1 - (cosh h * sin ψ0) ^ 2)) ^ 2 := by
        rw [div_pow, div_pow, sq_sqrt h1m_ψ.le, sq_sqrt h1m_0.le,
          div_lt_div_iff₀ h1m_ψ h1m_0, mul_pow, mul_pow, mul_pow, mul_pow]
        have hsc1 : cos ψ ^ 2 = 1 - sin ψ ^ 2 := by linarith [sin_sq_add_cos_sq ψ]
        have hsc2 : cos ψ0 ^ 2 = 1 - sin ψ0 ^ 2 := by linarith [sin_sq_add_cos_sq ψ0]
        rw [hsc1, hsc2]
        have hsq_s : sin ψ ^ 2 < sin ψ0 ^ 2 := (sq_lt_sq₀ hsin_nn (hsin0 ▸ hsq_pos.le)).2 hsin_lt
        have hdiff : cosh h ^ 2 * (1 - sin ψ0 ^ 2) * (1 - cosh h ^ 2 * sin ψ ^ 2) -
            cosh h ^ 2 * (1 - sin ψ ^ 2) * (1 - cosh h ^ 2 * sin ψ0 ^ 2) =
            cosh h ^ 2 * (cosh h ^ 2 - 1) * (sin ψ0 ^ 2 - sin ψ ^ 2) := by ring
        have hpos : 0 < cosh h ^ 2 * (cosh h ^ 2 - 1) * (sin ψ0 ^ 2 - sin ψ ^ 2) :=
          mul_pos (mul_pos (sq_pos_of_pos hch_pos) (by linarith)) (by linarith)
        linarith
      rw [hR0_eq] at hsq_lt
      have hcos_ψ : 0 ≤ cos ψ := cos_nonneg_of_mem_Icc ⟨by linarith, hψπ.le⟩
      have hq_nn : 0 ≤ cosh h * cos ψ / sqrt (1 - (cosh h * sin ψ) ^ 2) := by positivity
      nlinarith only [hsq_lt, hR, hq_nn, hcR0]
    have hψ0_le_a : ψ0 ≤ alpha d / 2 := by
      have ha0 : 0 < alpha d := alpha_pos d
      have haπ : alpha d < π := by
        dsimp [alpha]
        exact arccos_lt_pi.mpr (by linarith [div_nonneg (cosh_pos d).le (by positivity : (0 : ℝ) ≤ 1 + cosh d)])
      have hsin_a_sq : sin (alpha d / 2) ^ 2 = 1 / (2 * (1 + cosh d)) := by
        have := congrArg (· ^ 2) (cosh_half_mul_sin_half_alpha d)
        rw [mul_pow, cosh_half_sq] at this
        have hden : 1 + cosh d ≠ 0 := by positivity
        field_simp [hden] at this ⊢
        linarith
      have hch_ge : cosh (d / 2) ≤ cosh h :=
        cosh_strictMonoOn.monotoneOn (by simp; linarith) (by simp; linarith) hh
      have hch_sq_ge : (1 + cosh d) / 2 ≤ cosh h ^ 2 := by
        rw [← cosh_half_sq]
        exact (sq_le_sq₀ (cosh_pos _).le hch_pos.le).2 hch_ge
      have hs2_le : s2 ≤ sin (alpha d / 2) ^ 2 := by
        rw [hsin_a_sq]
        dsimp [s2]
        rw [div_le_div_iff₀ hden_pos (by positivity)]
        rw [cR0_sq]
        have h1d : 1 < cosh d := one_lt_cosh_of_pos hd
        have hfac : cosh h ^ 2 * ((1 + 2 * cosh d) / 3 - 1) -
            (2 * (1 + cosh d)) * ((1 + 2 * cosh d) / 3 - cosh h ^ 2) =
            (2 * (1 + cosh d) + (2 * cosh d - 2) / 3) * (cosh h ^ 2 - (1 + cosh d) / 2) := by ring
        have hnn : 0 ≤ (2 * (1 + cosh d) + (2 * cosh d - 2) / 3) * (cosh h ^ 2 - (1 + cosh d) / 2) :=
          mul_nonneg (by linarith) (by linarith)
        linarith
      have hsin_le : sin ψ0 ≤ sin (alpha d / 2) := by
        have h1 : 0 ≤ sin ψ0 := hsin0 ▸ hsq_pos.le
        have h2 : 0 ≤ sin (alpha d / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        exact (sq_le_sq₀ h1 h2).mp (by rwa [hsin0_sq])
      exact (strictMonoOn_sin.le_iff_le ⟨by linarith [pi_pos], hψ0_lt_pi2.le⟩
        ⟨by linarith [pi_pos], by linarith⟩).1 hsin_le
    have hT_eq_A : T h ψ0 = A_R0 d ψ0 := by
      dsimp [T, A_R0]
      have htan_eq : cR0 d * tan ψ0 = (cosh h * sin ψ0) / sqrt (1 - (cosh h * sin ψ0) ^ 2) := by
        rw [← hR0_eq, tan_eq_sin_div_cos]
        field_simp [hcos0_pos.ne']
      have hθ_eq : arctan (cR0 d * tan ψ0) = π / 2 - arccos (cosh h * sin ψ0) := by
        rw [htan_eq, ← arcsin_eq_pi_div_two_sub_arccos]
        let θ := arcsin (cosh h * sin ψ0)
        have hθ_lt : θ < π / 2 := arcsin_lt_pi_div_two.mpr hcs0_lt1
        have hθ_gt : -(π / 2) < θ := neg_pi_div_two_lt_arcsin.mpr (by linarith)
        have htan_θ : tan θ = (cosh h * sin ψ0) / sqrt (1 - (cosh h * sin ψ0) ^ 2) := by
          dsimp [θ]
          rw [tan_eq_sin_div_cos, sin_arcsin (by linarith) hcs0_lt1.le, cos_arcsin]
        rw [← htan_θ, arctan_tan hθ_gt hθ_lt]
      linarith
    have h1 : areaConst d * ψ0 ≤ T h ψ0 := by
      rw [hT_eq_A]
      exact A_R0_ge_areaConst hd hψ0_pos.le hψ0_le_a
    have h2 : areaConst d * (ψ - ψ0) ≤ T h ψ - T h ψ0 :=
      T_sub_ge_areaConst hd hh_pos hψ0_pos.le hψ0_le_ψ hψπ hb hR0_eq.ge
    linarith

lemma T_pair_ge_areaConst {d h ψ₁ ψ₂ : ℝ} (hd : 0 < d) (hh : d / 2 ≤ h)
    (h1_hi : ψ₁ < π / 2) (h2_hi : ψ₂ < π / 2)
    (hb₁ : |cosh h * sin ψ₁| < 1) (hb₂ : |cosh h * sin ψ₂| < 1)
    (hR₁ : cR0 d ≤ cosh h * cos ψ₁ / sqrt (1 - (cosh h * sin ψ₁) ^ 2))
    (hR₂ : cR0 d ≤ cosh h * cos ψ₂ / sqrt (1 - (cosh h * sin ψ₂) ^ 2))
    (hsum : 0 ≤ ψ₁ + ψ₂) :
    areaConst d * (ψ₁ + ψ₂) ≤ T h ψ₁ + T h ψ₂ := by
  have hh_pos : 0 < h := by linarith
  rcases le_or_gt 0 ψ₁ with h1 | h1 <;> rcases le_or_gt 0 ψ₂ with h2 | h2
  · have t1 := T_ge_areaConst hd hh h1 h1_hi (abs_lt.mp hb₁).2 hR₁
    have t2 := T_ge_areaConst hd hh h2 h2_hi (abs_lt.mp hb₂).2 hR₂
    linarith
  · have hφ0 : 0 ≤ -ψ₂ := by linarith
    have hle : -ψ₂ ≤ ψ₁ := by linarith
    have hRφ : cR0 d ≤ cosh h * cos (-ψ₂) / sqrt (1 - (cosh h * sin (-ψ₂)) ^ 2) := by
      simpa [cos_neg, sin_neg] using hR₂
    have hsub := T_sub_ge_areaConst hd hh_pos hφ0 hle h1_hi (abs_lt.mp hb₁).2 hRφ
    rw [T_neg] at hsub
    linarith
  · have hφ0 : 0 ≤ -ψ₁ := by linarith
    have hle : -ψ₁ ≤ ψ₂ := by linarith
    have hRφ : cR0 d ≤ cosh h * cos (-ψ₁) / sqrt (1 - (cosh h * sin (-ψ₁)) ^ 2) := by
      simpa [cos_neg, sin_neg] using hR₁
    have hsub := T_sub_ge_areaConst hd hh_pos hφ0 hle h2_hi (abs_lt.mp hb₂).2 hRφ
    rw [T_neg] at hsub
    linarith
  · linarith

/-! ## Part 4: Hyperbolic triangle circumcenter and adjacent Delaunay identities -/

noncomputable def hDist (u v : Vec3) : ℝ := arcosh (mink u v)

lemma hDist_nonneg {u v : Vec3} (hu : isHPoint u) (hv : isHPoint v) : 0 ≤ hDist u v :=
  arcosh_nonneg (mink_ge_one hu hv)

lemma cosh_hDist {u v : Vec3} (hu : isHPoint u) (hv : isHPoint v) :
    cosh (hDist u v) = mink u v :=
  cosh_arcosh (mink_ge_one hu hv)

lemma sinh_hDist {u v : Vec3} (hu : isHPoint u) (hv : isHPoint v) :
    sinh (hDist u v) = sqrt (mink u v ^ 2 - 1) := by
  have hnn : 0 ≤ sinh (hDist u v) := sinh_nonneg_iff.2 (hDist_nonneg hu hv)
  have hsq : sinh (hDist u v) ^ 2 = mink u v ^ 2 - 1 := by
    rw [← cosh_hDist hu hv]; linarith [cosh_sq_sub_sinh_sq (hDist u v)]
  rw [← hsq, sqrt_sq hnn]

lemma hDist_pos_of_ne {u v : Vec3} (hu : isHPoint u) (hv : isHPoint v) (hne : u ≠ v) :
    0 < hDist u v := by
  have hge := mink_ge_one hu hv
  have hgt : 1 < mink u v := hge.lt_of_ne (fun h => hne ((mink_eq_one_iff hu hv).mp h.symm))
  exact (arcosh_nonneg hge).lt_of_ne (fun h => hgt.ne' ((arcosh_eq_zero_iff hge).mp h.symm))

lemma hAngle_ge_alpha {d : ℝ} {u v w : Vec3} (hd : 0 < d)
    (hu : isHPoint u) (hv : isHPoint v) (hw : isHPoint w)
    (huv : mink u v = cosh d) (huw : mink u w = cosh d) (hvw : cosh d ≤ mink v w) :
    alpha d ≤ hAngle u v w := by
  have hc1 : 1 < cosh d := one_lt_cosh_of_pos hd
  have hne1 : u ≠ v := fun h => by subst h; rw [mink_self hu] at huv; linarith
  have hne2 : u ≠ w := fun h => by subst h; rw [mink_self hu] at huw; linarith
  have hcos := cos_hAngle hu hv hw hne1 hne2
  rw [huv, huw] at hcos
  have hsq_pos : 0 < cosh d ^ 2 - 1 := by nlinarith
  have hsqrt : sqrt (cosh d ^ 2 - 1) * sqrt (cosh d ^ 2 - 1) = cosh d ^ 2 - 1 :=
    mul_self_sqrt hsq_pos.le
  rw [hsqrt] at hcos
  have hle : cos (hAngle u v w) ≤ cos (alpha d) := by
    rw [hcos]
    dsimp [alpha]
    rw [cos_arccos (by linarith [div_nonneg (cosh_pos d).le (by positivity : (0 : ℝ) ≤ 1 + cosh d)])
      ((div_le_one (by positivity)).2 (by linarith))]
    have hfac : cosh d / (1 + cosh d) = (cosh d * cosh d - cosh d) / (cosh d ^ 2 - 1) := by
      have h1 : 1 + cosh d ≠ 0 := by positivity
      have h2 : cosh d ^ 2 - 1 ≠ 0 := hsq_pos.ne'
      field_simp [h1, h2]
      ring
    rw [hfac]
    exact div_le_div_of_nonneg_right (by linarith) hsq_pos.le
  have ha0 : 0 ≤ alpha d := (alpha_pos d).le
  have haπ : alpha d ≤ π := by dsimp [alpha]; exact arccos_le_pi _
  exact (strictAntiOn_cos.le_iff_ge ⟨hAngle_nonneg u v w, hAngle_le_pi u v w⟩ ⟨ha0, haπ⟩).mp hle

lemma hAngle_eq_of_mink {u v w u' v' w' : Vec3}
    (hu : isHPoint u) (hv : isHPoint v) (hw : isHPoint w)
    (hu' : isHPoint u') (hv' : isHPoint v') (hw' : isHPoint w')
    (huv : u ≠ v) (huw : u ≠ w)
    (hm1 : mink u' v' = mink u v) (hm2 : mink u' w' = mink u w) (hm3 : mink v' w' = mink v w) :
    hAngle u' v' w' = hAngle u v w := by
  have huv' : u' ≠ v' := fun h => by
    subst h; rw [mink_self hu'] at hm1; exact huv ((mink_eq_one_iff hu hv).mp hm1.symm)
  have huw' : u' ≠ w' := fun h => by
    subst h; rw [mink_self hu'] at hm2; exact huw ((mink_eq_one_iff hu hw).mp hm2.symm)
  have hcos : cos (hAngle u' v' w') = cos (hAngle u v w) := by
    rw [cos_hAngle hu' hv' hw' huv' huw', cos_hAngle hu hv hw huv huw, hm1, hm2, hm3]
  exact injOn_cos ⟨hAngle_nonneg u' v' w', hAngle_le_pi u' v' w'⟩
    ⟨hAngle_nonneg u v w, hAngle_le_pi u v w⟩ hcos

/-- Positive counterclockwise argument in (0, 2*pi] for a nonzero complex number. -/
noncomputable def argPos (z : ℂ) : ℝ :=
  if 0 < z.arg then z.arg else z.arg + 2 * π

lemma argPos_pos (z : ℂ) : 0 < argPos z := by
  dsimp [argPos]
  split_ifs with h
  · exact h
  · linarith [Complex.neg_pi_lt_arg z, pi_pos]

lemma argPos_lt_two_pi {z : ℂ} (hz : z ≠ 0) (hnot : ¬(0 < z.re ∧ z.im = 0)) :
    argPos z < 2 * π := by
  dsimp [argPos]
  split_ifs with h
  · linarith [Complex.arg_le_pi z, pi_pos]
  · push Not at h
    have hlt : z.arg < 0 := by
      apply h.lt_of_ne
      intro heq
      have him := Complex.sin_arg z
      have hre := Complex.cos_arg hz
      rw [heq, sin_zero] at him
      rw [heq, cos_zero] at hre
      have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hzim : z.im = 0 := (div_eq_zero_iff.mp him.symm).resolve_right hn.ne'
      have hzre : 0 < z.re := by
        have : z.re = ‖z‖ := (div_eq_one_iff_eq hn.ne').mp hre.symm
        linarith
      exact hnot ⟨hzre, hzim⟩
    linarith

lemma cos_argPos (z : ℂ) : cos (argPos z) = cos z.arg := by
  dsimp [argPos]
  split_ifs
  · rfl
  · exact cos_add_two_pi _

lemma sin_argPos (z : ℂ) : sin (argPos z) = sin z.arg := by
  dsimp [argPos]
  split_ifs
  · rfl
  · exact sin_add_two_pi _

lemma argPos_eq_of_eq_norm {z₁ z₂ : ℂ} (h1 : z₁ ≠ 0) (h2 : z₂ ≠ 0) (hn : ‖z₁‖ = ‖z₂‖)
    (hne : z₁ ≠ z₂) :
    0 < argPos (z₂ / z₁) ∧ argPos (z₂ / z₁) < 2 * π := by
  have hq : z₂ / z₁ ≠ 0 := div_ne_zero h2 h1
  refine ⟨argPos_pos _, argPos_lt_two_pi hq ?_⟩
  rintro ⟨hre, him⟩
  have hnorm : ‖z₂ / z₁‖ = 1 := by rw [norm_div, hn, div_self (norm_ne_zero_iff.mpr h2)]
  have hns : Complex.normSq (z₂ / z₁) = 1 := by
    have := congrArg (· ^ 2) hnorm
    rw [Complex.norm_def, sq_sqrt (Complex.normSq_nonneg _), one_pow] at this
    exact this
  rw [Complex.normSq_apply, him, mul_zero, add_zero] at hns
  have hre1 : (z₂ / z₁).re = 1 := by nlinarith
  have hq1 : z₂ / z₁ = 1 := Complex.ext hre1 him
  exact hne ((div_eq_one_iff_eq h1).mp hq1).symm

lemma exp_I_argPos {z : ℂ} (hz : z ≠ 0) :
    Complex.exp (Complex.I * (argPos z : ℂ)) = z / (‖z‖ : ℂ) := by
  rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    cos_argPos, sin_argPos]
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [Complex.exp_mul_I] at h
  have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  apply eq_div_of_mul_eq hn
  rw [mul_comm]
  simp [h]

lemma sum_argPos_circle {z₁ z₂ z₃ : ℂ} (h1 : z₁ ≠ 0) (h2 : z₂ ≠ 0) (h3 : z₃ ≠ 0)
    (hn12 : ‖z₁‖ = ‖z₂‖) (hn23 : ‖z₂‖ = ‖z₃‖)
    (h12 : z₁ ≠ z₂) (h23 : z₂ ≠ z₃) (h31 : z₃ ≠ z₁) :
    let b1 := argPos (z₂ / z₁) / 2
    let b2 := argPos (z₃ / z₂) / 2
    let b3 := argPos (z₁ / z₃) / 2
    (b1 + b2 + b3 = π ∨ b1 + b2 + b3 = 2 * π) ∧
    (0 < b1 ∧ b1 < π) ∧ (0 < b2 ∧ b2 < π) ∧ (0 < b3 ∧ b3 < π) := by
  have ha1 := argPos_eq_of_eq_norm h1 h2 hn12 h12
  have ha2 := argPos_eq_of_eq_norm h2 h3 hn23 h23
  have ha3 := argPos_eq_of_eq_norm h3 h1 (hn12.trans hn23).symm h31
  set a1 := argPos (z₂ / z₁)
  set a2 := argPos (z₃ / z₂)
  set a3 := argPos (z₁ / z₃)
  have he1 : Complex.exp (Complex.I * (a1 : ℂ)) = z₂ / z₁ := by
    have h := exp_I_argPos (div_ne_zero h2 h1)
    rw [norm_div, hn12, div_self (norm_ne_zero_iff.mpr h2), Complex.ofReal_one, div_one] at h
    exact h
  have he2 : Complex.exp (Complex.I * (a2 : ℂ)) = z₃ / z₂ := by
    have h := exp_I_argPos (div_ne_zero h3 h2)
    rw [norm_div, hn23, div_self (norm_ne_zero_iff.mpr h3), Complex.ofReal_one, div_one] at h
    exact h
  have he3 : Complex.exp (Complex.I * (a3 : ℂ)) = z₁ / z₃ := by
    have h := exp_I_argPos (div_ne_zero h1 h3)
    rw [norm_div, ← hn23, ← hn12, div_self (norm_ne_zero_iff.mpr h1), Complex.ofReal_one, div_one] at h
    exact h
  have hprod : Complex.exp (Complex.I * ((a1 + a2 + a3 : ℝ) : ℂ)) = 1 := by
    push_cast
    rw [mul_add, mul_add, Complex.exp_add, Complex.exp_add, he1, he2, he3]
    field_simp [h1, h2, h3]
  have hmul : ∃ k : ℤ, ((a1 + a2 + a3 : ℝ) : ℂ) * Complex.I = k * (2 * π * Complex.I) := by
    rw [← Complex.exp_eq_one_iff]
    simpa [mul_comm] using hprod
  obtain ⟨k, hk⟩ := hmul
  have hreal : a1 + a2 + a3 = (k : ℝ) * (2 * π) := by
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hk' : ((a1 + a2 + a3 : ℝ) : ℂ) = (((k : ℝ) * (2 * π) : ℝ) : ℂ) := by
      apply mul_right_cancel₀ hI
      push_cast
      simpa [mul_assoc] using hk
    exact Complex.ofReal_injective hk'
  have hk_lo : (0 : ℝ) < k := by nlinarith [ha1.1, ha2.1, ha3.1, pi_pos]
  have hk_hi : (k : ℝ) < 3 := by nlinarith [ha1.2, ha2.2, ha3.2, pi_pos]
  have hk12 : k = 1 ∨ k = 2 := by
    have h1' : (0 : ℤ) < k := by exact_mod_cast hk_lo
    have h2' : k < 3 := by exact_mod_cast hk_hi
    omega
  refine ⟨?_, ⟨by linarith [ha1.1], by linarith [ha1.2]⟩,
    ⟨by linarith [ha2.1], by linarith [ha2.2]⟩, ⟨by linarith [ha3.1], by linarith [ha3.2]⟩⟩
  rcases hk12 with rfl | rfl
  · left; push_cast at hreal; linarith
  · right; push_cast at hreal; linarith

lemma sin_two_sum_eq_four_mul {b1 b2 b3 : ℝ} (h : b1 + b2 + b3 = π) :
    sin (2 * b1) + sin (2 * b2) + sin (2 * b3) = 4 * sin b1 * sin b2 * sin b3 := by
  have hb3 : b3 = π - (b1 + b2) := by linarith
  rw [hb3, show 2 * (π - (b1 + b2)) = 2 * π - (2 * b1 + 2 * b2) by ring,
    sin_two_pi_sub, sin_pi_sub, sin_add, sin_add, sin_two_mul, sin_two_mul, cos_two_mul,
    cos_two_mul]
  linear_combination
    -4 * sin b1 * cos b1 * sin_sq_add_cos_sq b2 -
    4 * sin b2 * cos b2 * sin_sq_add_cos_sq b1

lemma sin_two_sum_eq_neg_four_mul {b1 b2 b3 : ℝ} (h : b1 + b2 + b3 = 2 * π) :
    sin (2 * b1) + sin (2 * b2) + sin (2 * b3) = -(4 * sin b1 * sin b2 * sin b3) := by
  have hb3 : b3 = 2 * π - (b1 + b2) := by linarith
  rw [hb3, show 2 * (2 * π - (b1 + b2)) = (2 * π - (2 * b1 + 2 * b2)) + 2 * π by ring,
    sin_add_two_pi, sin_two_pi_sub, sin_two_pi_sub, sin_add, sin_add, sin_two_mul, sin_two_mul,
    cos_two_mul, cos_two_mul]
  linear_combination
    -4 * sin b1 * cos b1 * sin_sq_add_cos_sq b2 -
    4 * sin b2 * cos b2 * sin_sq_add_cos_sq b1

lemma circle_dot_cross {cR : ℝ} (hcR : 1 < cR) {p q : Vec3} {zp zq : ℂ} {b : ℝ}
    (hzp : zp = ⟨p.x, p.y⟩) (hzq : zq = ⟨q.x, q.y⟩)
    (hnp : ‖zp‖ = sqrt (cR ^ 2 - 1)) (hnq : ‖zq‖ = sqrt (cR ^ 2 - 1))
    (hb : 2 * b = argPos (zq / zp)) :
    p.x * q.x + p.y * q.y = (cR ^ 2 - 1) * cos (2 * b) ∧
    p.x * q.y - p.y * q.x = (cR ^ 2 - 1) * sin (2 * b) := by
  have hsR_pos : 0 < sqrt (cR ^ 2 - 1) := sqrt_pos.mpr (by nlinarith)
  have hzp_ne : zp ≠ 0 := norm_pos_iff.mp (hnp ▸ hsR_pos)
  have hzq_ne : zq ≠ 0 := norm_pos_iff.mp (hnq ▸ hsR_pos)
  have hq_ne : zq / zp ≠ 0 := div_ne_zero hzq_ne hzp_ne
  have hnorm_q : ‖zq / zp‖ = 1 := by rw [norm_div, hnq, hnp, div_self hsR_pos.ne']
  have hns_p : Complex.normSq zp = cR ^ 2 - 1 := by
    have := congrArg (· ^ 2) hnp
    rw [Complex.norm_def, sq_sqrt (Complex.normSq_nonneg _), sq_sqrt (by nlinarith)] at this
    exact this
  have hcos_q : (zq / zp).re = cos (2 * b) := by
    rw [hb, cos_argPos, Complex.cos_arg hq_ne, hnorm_q, div_one]
  have hsin_q : (zq / zp).im = sin (2 * b) := by
    rw [hb, sin_argPos, Complex.sin_arg, hnorm_q, div_one]
  rw [Complex.div_re, hns_p, hzp, hzq] at hcos_q
  rw [Complex.div_im, hns_p, hzp, hzq] at hsin_q
  have hden : cR ^ 2 - 1 ≠ 0 := by nlinarith
  have hc' : (q.x * p.x + q.y * p.y) / (cR ^ 2 - 1) = cos (2 * b) := by
    simpa [add_div] using hcos_q
  have hs' : (q.y * p.x - q.x * p.y) / (cR ^ 2 - 1) = sin (2 * b) := by
    simpa [sub_div] using hsin_q
  constructor
  · have := (div_eq_iff hden).mp hc'; linarith
  · have := (div_eq_iff hden).mp hs'; linarith

noncomputable def circlePhi (cR b : ℝ) : ℝ := arctan (cos b / (cR * sin b))

lemma circlePhi_props {cR : ℝ} (hcR : 1 < cR) {p q : Vec3} (hp : isHPoint p) (hq : isHPoint q)
    {b : ℝ} (hb0 : 0 < b) (hbπ : b < π)
    (hmpq : mink p q = 1 + 2 * (cR ^ 2 - 1) * sin b ^ 2) :
    let hh := hDist p q / 2
    |circlePhi cR b| < π / 2 ∧
    cosh hh = sqrt (1 + (cR ^ 2 - 1) * sin b ^ 2) ∧
    cosh hh * sin (circlePhi cR b) = cos b ∧
    cosh hh * cos (circlePhi cR b) = cR * sin b ∧
    |cosh hh * sin (circlePhi cR b)| < 1 ∧
    cosh hh * cos (circlePhi cR b) / sqrt (1 - (cosh hh * sin (circlePhi cR b)) ^ 2) = cR ∧
    T hh (circlePhi cR b) = π / 2 - circlePhi cR b - b := by
  have hsb : 0 < sin b := sin_pos_of_pos_of_lt_pi hb0 hbπ
  have hch_eq : cosh (hDist p q / 2) = sqrt (1 + (cR ^ 2 - 1) * sin b ^ 2) := by
    have hsq : cosh (hDist p q / 2) ^ 2 = 1 + (cR ^ 2 - 1) * sin b ^ 2 := by
      rw [cosh_half_sq, cosh_hDist hp hq, hmpq]; ring
    rw [← hsq, sqrt_sq (cosh_pos _).le]
  have hrad_pos : 0 < 1 + (cR ^ 2 - 1) * sin b ^ 2 :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (by nlinarith only [hcR]) (sq_nonneg _))
  have hden_eq : 1 + (cos b / (cR * sin b)) ^ 2 =
      (1 + (cR ^ 2 - 1) * sin b ^ 2) / (cR * sin b) ^ 2 := by
    have hc0 : cR * sin b ≠ 0 := by positivity
    field_simp [hc0]
    nlinarith only [sin_sq_add_cos_sq b]
  have hsqrt_den : sqrt (1 + (cos b / (cR * sin b)) ^ 2) =
      cosh (hDist p q / 2) / (cR * sin b) := by
    rw [hden_eq, sqrt_div hrad_pos.le, sqrt_sq (by positivity : 0 ≤ cR * sin b), ← hch_eq]
  have hcos_phi : cos (circlePhi cR b) = cR * sin b / cosh (hDist p q / 2) := by
    dsimp [circlePhi]
    rw [cos_arctan, hsqrt_den, one_div_div]
  have hsin_phi : sin (circlePhi cR b) = cos b / cosh (hDist p q / 2) := by
    dsimp [circlePhi]
    rw [sin_arctan, hsqrt_den]
    have hc0 : cR * sin b ≠ 0 := by positivity
    have hch0 : cosh (hDist p q / 2) ≠ 0 := (cosh_pos _).ne'
    field_simp [hc0, hch0]
  have hch_sin : cosh (hDist p q / 2) * sin (circlePhi cR b) = cos b := by
    rw [hsin_phi, mul_div_cancel₀ _ (cosh_pos _).ne']
  have hch_cos : cosh (hDist p q / 2) * cos (circlePhi cR b) = cR * sin b := by
    rw [hcos_phi, mul_div_cancel₀ _ (cosh_pos _).ne']
  have hcos_lt : |cos b| < 1 := by
    rw [abs_lt]
    constructor
    · rw [show (-1 : ℝ) = cos π from cos_pi.symm]
      exact strictAntiOn_cos ⟨hb0.le, hbπ.le⟩ ⟨pi_pos.le, le_rfl⟩ hbπ
    · rw [show (1 : ℝ) = cos 0 from cos_zero.symm]
      exact strictAntiOn_cos ⟨le_rfl, pi_pos.le⟩ ⟨hb0.le, hbπ.le⟩ hb0
  refine ⟨abs_lt.mpr ⟨neg_pi_div_two_lt_arctan _, arctan_lt_pi_div_two _⟩,
    hch_eq, hch_sin, hch_cos, hch_sin ▸ hcos_lt, ?_, ?_⟩
  · rw [hch_cos, hch_sin, show 1 - cos b ^ 2 = sin b ^ 2 by linarith [sin_sq_add_cos_sq b],
      sqrt_sq hsb.le, mul_div_cancel_right₀ _ hsb.ne']
  · dsimp [T]; rw [hch_sin, arccos_cos hb0.le hbπ.le]

lemma circle_hAngle_eq {cR : ℝ} (hcR : 1 < cR) {a b c : Vec3}
    (ha : isHPoint a) (hb : isHPoint b) (hc : isHPoint c)
    (hab_ne : a ≠ b) (hac_ne : a ≠ c) {ba bb bc : ℝ}
    (hba0 : 0 < ba) (hbaπ : ba < π) (hbb0 : 0 < bb) (hbbπ : bb < π)
    (hbc0 : 0 < bc) (hbcπ : bc < π) (hsum : ba + bb + bc = π)
    (hmab : mink a b = 1 + 2 * (cR ^ 2 - 1) * sin ba ^ 2)
    (hmac : mink a c = 1 + 2 * (cR ^ 2 - 1) * sin bc ^ 2)
    (hmbc : mink b c = 1 + 2 * (cR ^ 2 - 1) * sin bb ^ 2) :
    hAngle a b c = circlePhi cR ba + circlePhi cR bc := by
  have hsR_pos : 0 < sqrt (cR ^ 2 - 1) := sqrt_pos.mpr (by nlinarith)
  have hsba : 0 < sin ba := sin_pos_of_pos_of_lt_pi hba0 hbaπ
  have hsbb : 0 < sin bb := sin_pos_of_pos_of_lt_pi hbb0 hbbπ
  have hsbc : 0 < sin bc := sin_pos_of_pos_of_lt_pi hbc0 hbcπ
  have hpa := circlePhi_props hcR ha hb hba0 hbaπ hmab
  have hpc := circlePhi_props hcR ha hc hbc0 hbcπ hmac
  have hsum_pos : 0 < circlePhi cR ba + circlePhi cR bc := by
    have h1 : -circlePhi cR bc < circlePhi cR ba := by
      dsimp [circlePhi]
      rw [← arctan_neg]
      apply arctan_strictMono
      have hdiff : cos ba / (cR * sin ba) - -(cos bc / (cR * sin bc)) =
          sin (ba + bc) / (cR * sin ba * sin bc) := by
        rw [sin_add]
        have h1' : cR * sin ba ≠ 0 := by positivity
        have h2' : cR * sin bc ≠ 0 := by positivity
        field_simp [h1', h2']
        ring
      have hsin_sum : sin (ba + bc) = sin bb := by
        rw [show ba + bc = π - bb by linarith, sin_pi_sub]
      rw [hsin_sum] at hdiff
      have hpos : 0 < sin bb / (cR * sin ba * sin bc) := by positivity
      linarith
    linarith
  have hsum_lt_pi : circlePhi cR ba + circlePhi cR bc < π := by
    dsimp [circlePhi]
    linarith [arctan_lt_pi_div_two (cos ba / (cR * sin ba)),
      arctan_lt_pi_div_two (cos bc / (cR * sin bc))]
  have hcos_eq : cos (hAngle a b c) = cos (circlePhi cR ba + circlePhi cR bc) := by
    rw [cos_hAngle ha hb hc hab_ne hac_ne, cos_add]
    have hsab : sqrt (mink a b ^ 2 - 1) = 2 * sqrt (cR ^ 2 - 1) * sin ba * cosh (hDist a b / 2) := by
      rw [← sinh_hDist ha hb, show hDist a b = 2 * (hDist a b / 2) by ring, sinh_two_mul]
      have hsh : sinh (hDist a b / 2) = sqrt (cR ^ 2 - 1) * sin ba := by
        have hnn : 0 ≤ sinh (hDist a b / 2) := sinh_nonneg_iff.2 (by linarith [hDist_nonneg ha hb])
        have hsq : sinh (hDist a b / 2) ^ 2 = (sqrt (cR ^ 2 - 1) * sin ba) ^ 2 := by
          rw [mul_pow, sq_sqrt (by nlinarith : 0 ≤ cR ^ 2 - 1)]
          have h1 := cosh_half_sq (hDist a b)
          have h2 := cosh_sq_sub_sinh_sq (hDist a b / 2)
          rw [cosh_hDist ha hb, hmab] at h1
          linarith
        nlinarith [mul_nonneg hsR_pos.le hsba.le]
      rw [hsh]; ring
    have hsac : sqrt (mink a c ^ 2 - 1) = 2 * sqrt (cR ^ 2 - 1) * sin bc * cosh (hDist a c / 2) := by
      rw [← sinh_hDist ha hc, show hDist a c = 2 * (hDist a c / 2) by ring, sinh_two_mul]
      have hsh : sinh (hDist a c / 2) = sqrt (cR ^ 2 - 1) * sin bc := by
        have hnn : 0 ≤ sinh (hDist a c / 2) := sinh_nonneg_iff.2 (by linarith [hDist_nonneg ha hc])
        have hsq : sinh (hDist a c / 2) ^ 2 = (sqrt (cR ^ 2 - 1) * sin bc) ^ 2 := by
          rw [mul_pow, sq_sqrt (by nlinarith : 0 ≤ cR ^ 2 - 1)]
          have h1 := cosh_half_sq (hDist a c)
          have h2 := cosh_sq_sub_sinh_sq (hDist a c / 2)
          rw [cosh_hDist ha hc, hmac] at h1
          linarith
        nlinarith [mul_nonneg hsR_pos.le hsbc.le]
      rw [hsh]; ring
    have hcha0 : cosh (hDist a b / 2) ≠ 0 := (cosh_pos _).ne'
    have hchc0 : cosh (hDist a c / 2) ≠ 0 := (cosh_pos _).ne'
    have hca : cos (circlePhi cR ba) = cR * sin ba / cosh (hDist a b / 2) :=
      (eq_div_iff hcha0).2 (by linarith [hpa.2.2.2.1])
    have hsa : sin (circlePhi cR ba) = cos ba / cosh (hDist a b / 2) :=
      (eq_div_iff hcha0).2 (by linarith [hpa.2.2.1])
    have hcc : cos (circlePhi cR bc) = cR * sin bc / cosh (hDist a c / 2) :=
      (eq_div_iff hchc0).2 (by linarith [hpc.2.2.2.1])
    have hsc : sin (circlePhi cR bc) = cos bc / cosh (hDist a c / 2) :=
      (eq_div_iff hchc0).2 (by linarith [hpc.2.2.1])
    rw [hsab, hsac, hmab, hmac, hmbc, hca, hsa, hcc, hsc]
    have hsb_eq : sin bb = sin ba * cos bc + cos ba * sin bc := by
      rw [show bb = π - (ba + bc) by linarith, sin_pi_sub, sin_add]
    rw [hsb_eq]
    have h1' : sqrt (cR ^ 2 - 1) ≠ 0 := hsR_pos.ne'
    field_simp [h1', hsba.ne', hsbc.ne', hcha0, hchc0]
    have hsqR : sqrt (cR ^ 2 - 1) ^ 2 = cR ^ 2 - 1 := sq_sqrt (by nlinarith only [hcR])
    rw [hsqR]
    linear_combination
      -(2 * (cR ^ 2 - 1) * sin ba ^ 2) * sin_sq_add_cos_sq bc -
      (2 * (cR ^ 2 - 1) * sin bc ^ 2) * sin_sq_add_cos_sq ba
  exact injOn_cos ⟨hAngle_nonneg a b c, hAngle_le_pi a b c⟩ ⟨hsum_pos.le, hsum_lt_pi.le⟩ hcos_eq

lemma tri_circumcenter_decomp_origin {d cR : ℝ} {u v w : Vec3} (hd : 0 < d)
    (hu : isHPoint u) (hv : isHPoint v) (hw : isHPoint w)
    (hor : 0 < det3 u v w)
    (hut : u.t = cR) (hvt : v.t = cR) (hwt : w.t = cR)
    (huv_d : cosh d ≤ mink u v) (hvw_d : cosh d ≤ mink v w) (hwu_d : cosh d ≤ mink w u) :
    let A := hAngle u v w
    let B := hAngle v w u
    let C := hAngle w u v
    let ψ_uv := (A + B - C) / 2
    let ψ_vw := (B + C - A) / 2
    let ψ_wu := (C + A - B) / 2
    let h_uv := hDist u v / 2
    let h_vw := hDist v w / 2
    let h_wu := hDist w u / 2
    cR0 d ≤ cR ∧
    (|ψ_uv| < π / 2 ∧ |cosh h_uv * sin ψ_uv| < 1 ∧
      cosh h_uv * cos ψ_uv / sqrt (1 - (cosh h_uv * sin ψ_uv) ^ 2) = cR) ∧
    (|ψ_vw| < π / 2 ∧ |cosh h_vw * sin ψ_vw| < 1 ∧
      cosh h_vw * cos ψ_vw / sqrt (1 - (cosh h_vw * sin ψ_vw) ^ 2) = cR) ∧
    (|ψ_wu| < π / 2 ∧ |cosh h_wu * sin ψ_wu| < 1 ∧
      cosh h_wu * cos ψ_wu / sqrt (1 - (cosh h_wu * sin ψ_wu) ^ 2) = cR) ∧
    π - (A + B + C) = 2 * (T h_uv ψ_uv + T h_vw ψ_vw + T h_wu ψ_wu) ∧
    (mink u v ≤ mink v w → mink u v ≤ mink w u → 0 < ψ_uv) ∧
    (0 < det3 ⟨0, 0, 1⟩ u v ↔ 0 < ψ_uv) ∧
    (det3 ⟨0, 0, 1⟩ u v = 0 ↔ ψ_uv = 0) := by
  have hc1 : 1 < cosh d := one_lt_cosh_of_pos hd
  have huv_ne : u ≠ v := fun h => by subst h; rw [mink_self hu] at huv_d; linarith
  have hvw_ne : v ≠ w := fun h => by subst h; rw [mink_self hv] at hvw_d; linarith
  have hwu_ne : w ≠ u := fun h => by subst h; rw [mink_self hw] at hwu_d; linarith
  let z1 : ℂ := ⟨u.x, u.y⟩
  let z2 : ℂ := ⟨v.x, v.y⟩
  let z3 : ℂ := ⟨w.x, w.y⟩
  have hns1 : Complex.normSq z1 = cR ^ 2 - 1 := by
    rw [Complex.normSq_apply]; dsimp [z1]; have := hu.2; rw [hut] at this; linear_combination -this
  have hns2 : Complex.normSq z2 = cR ^ 2 - 1 := by
    rw [Complex.normSq_apply]; dsimp [z2]; have := hv.2; rw [hvt] at this; linear_combination -this
  have hns3 : Complex.normSq z3 = cR ^ 2 - 1 := by
    rw [Complex.normSq_apply]; dsimp [z3]; have := hw.2; rw [hwt] at this; linear_combination -this
  have h12_ne : z1 ≠ z2 := fun h => huv_ne (Vec3.ext (congrArg Complex.re h) (congrArg Complex.im h) (hut.trans hvt.symm))
  have h23_ne : z2 ≠ z3 := fun h => hvw_ne (Vec3.ext (congrArg Complex.re h) (congrArg Complex.im h) (hvt.trans hwt.symm))
  have h31_ne : z3 ≠ z1 := fun h => hwu_ne (Vec3.ext (congrArg Complex.re h) (congrArg Complex.im h) (hwt.trans hut.symm))
  have hcR_gt1 : 1 < cR := by
    have hge : 1 ≤ cR := hut ▸ isHPoint_t_ge_one hu
    apply hge.lt_of_ne
    intro h1
    have hz1 : z1 = 0 := Complex.normSq_eq_zero.mp (by rw [hns1, ← h1]; ring)
    have hz2 : z2 = 0 := Complex.normSq_eq_zero.mp (by rw [hns2, ← h1]; ring)
    exact h12_ne (hz1.trans hz2.symm)
  have hsR_pos : 0 < sqrt (cR ^ 2 - 1) := sqrt_pos.mpr (by nlinarith)
  have hn1 : ‖z1‖ = sqrt (cR ^ 2 - 1) := by rw [Complex.norm_def, hns1]
  have hn2 : ‖z2‖ = sqrt (cR ^ 2 - 1) := by rw [Complex.norm_def, hns2]
  have hn3 : ‖z3‖ = sqrt (cR ^ 2 - 1) := by rw [Complex.norm_def, hns3]
  have hz1_ne : z1 ≠ 0 := norm_pos_iff.mp (hn1 ▸ hsR_pos)
  have hz2_ne : z2 ≠ 0 := norm_pos_iff.mp (hn2 ▸ hsR_pos)
  have hz3_ne : z3 ≠ 0 := norm_pos_iff.mp (hn3 ▸ hsR_pos)
  obtain ⟨hb_cases, ⟨hb1_0, hb1_π⟩, ⟨hb2_0, hb2_π⟩, ⟨hb3_0, hb3_π⟩⟩ :=
    sum_argPos_circle hz1_ne hz2_ne hz3_ne (hn1.trans hn2.symm) (hn2.trans hn3.symm) h12_ne h23_ne h31_ne
  generalize hb1_eq : argPos (z2 / z1) / 2 = b1 at *
  generalize hb2_eq : argPos (z3 / z2) / 2 = b2 at *
  generalize hb3_eq : argPos (z1 / z3) / 2 = b3 at *
  have hdc1 := circle_dot_cross hcR_gt1 (p := u) (q := v) (b := b1) rfl rfl hn1 hn2 (by linarith [hb1_eq])
  have hdc2 := circle_dot_cross hcR_gt1 (p := v) (q := w) (b := b2) rfl rfl hn2 hn3 (by linarith [hb2_eq])
  have hdc3 := circle_dot_cross hcR_gt1 (p := w) (q := u) (b := b3) rfl rfl hn3 hn1 (by linarith [hb3_eq])
  have hdet_eq : det3 u v w = cR * (cR ^ 2 - 1) * (sin (2 * b1) + sin (2 * b2) + sin (2 * b3)) := by
    dsimp [det3]; rw [hut, hvt, hwt]
    linear_combination cR * hdc1.2 + cR * hdc2.2 + cR * hdc3.2
  have hsb1 : 0 < sin b1 := sin_pos_of_pos_of_lt_pi hb1_0 hb1_π
  have hsb2 : 0 < sin b2 := sin_pos_of_pos_of_lt_pi hb2_0 hb2_π
  have hsb3 : 0 < sin b3 := sin_pos_of_pos_of_lt_pi hb3_0 hb3_π
  have hsum_pi : b1 + b2 + b3 = π := by
    rcases hb_cases with h1 | h2
    · exact h1
    · exfalso
      rw [sin_two_sum_eq_neg_four_mul h2] at hdet_eq
      have hp1 : 0 < cR * (cR ^ 2 - 1) := by nlinarith
      have hp2 : 0 < 4 * sin b1 * sin b2 * sin b3 := by positivity
      nlinarith only [hdet_eq, hor, hp1, hp2]
  have hmink_b1 : mink u v = 1 + 2 * (cR ^ 2 - 1) * sin b1 ^ 2 := by
    dsimp [mink]; rw [hut, hvt]; have h1 := hdc1.1; rw [cos_two_mul'] at h1
    linear_combination -h1 - (cR ^ 2 - 1) * sin_sq_add_cos_sq b1
  have hmink_b2 : mink v w = 1 + 2 * (cR ^ 2 - 1) * sin b2 ^ 2 := by
    dsimp [mink]; rw [hvt, hwt]; have h1 := hdc2.1; rw [cos_two_mul'] at h1
    linear_combination -h1 - (cR ^ 2 - 1) * sin_sq_add_cos_sq b2
  have hmink_b3 : mink w u = 1 + 2 * (cR ^ 2 - 1) * sin b3 ^ 2 := by
    dsimp [mink]; rw [hwt, hut]; have h1 := hdc3.1; rw [cos_two_mul'] at h1
    linear_combination -h1 - (cR ^ 2 - 1) * sin_sq_add_cos_sq b3
  have hcR2 : 1 < cR ^ 2 := by nlinarith only [hcR_gt1]
  have hcR0_le : cR0 d ≤ cR := by
    have hsin_le : ∃ b, 0 < b ∧ b ≤ π / 3 ∧ cosh d ≤ 1 + 2 * (cR ^ 2 - 1) * sin b ^ 2 := by
      rcases le_or_gt b1 (π / 3) with h1 | h1
      · exact ⟨b1, hb1_0, h1, hmink_b1 ▸ huv_d⟩
      · rcases le_or_gt b2 (π / 3) with h2 | h2
        · exact ⟨b2, hb2_0, h2, hmink_b2 ▸ hvw_d⟩
        · exact ⟨b3, hb3_0, by linarith, hmink_b3 ▸ hwu_d⟩
    obtain ⟨b, hb0, hb3', hcd⟩ := hsin_le
    have hsb_le : sin b ≤ sin (π / 3) :=
      strictMonoOn_sin.monotoneOn ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
        ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ hb3'
    have hsb_sq : sin b ^ 2 ≤ 3 / 4 := by
      have hnn : 0 ≤ sin b := sin_nonneg_of_nonneg_of_le_pi hb0.le (by linarith [pi_pos])
      have hsq := (sq_le_sq₀ hnn (by rw [sin_pi_div_three]; positivity)).2 hsb_le
      rw [sin_pi_div_three, div_pow, sq_sqrt (by norm_num)] at hsq
      linarith
    have hsq_bound : cR0 d ^ 2 ≤ cR ^ 2 := by
      rw [cR0_sq]
      nlinarith only [hcd, hsb_sq, hcR2]
    exact (sq_le_sq₀ (sqrt_nonneg _) (by linarith)).mp hsq_bound
  have hp1 := circlePhi_props hcR_gt1 hu hv hb1_0 hb1_π hmink_b1
  have hp2 := circlePhi_props hcR_gt1 hv hw hb2_0 hb2_π hmink_b2
  have hp3 := circlePhi_props hcR_gt1 hw hu hb3_0 hb3_π hmink_b3
  have hA : hAngle u v w = circlePhi cR b1 + circlePhi cR b3 :=
    circle_hAngle_eq hcR_gt1 hu hv hw huv_ne hwu_ne.symm hb1_0 hb1_π hb2_0 hb2_π hb3_0 hb3_π
      hsum_pi hmink_b1 (mink_comm u w ▸ hmink_b3) hmink_b2
  have hB : hAngle v w u = circlePhi cR b2 + circlePhi cR b1 :=
    circle_hAngle_eq hcR_gt1 hv hw hu hvw_ne huv_ne.symm hb2_0 hb2_π hb3_0 hb3_π hb1_0 hb1_π
      (by linarith) hmink_b2 (mink_comm v u ▸ hmink_b1) hmink_b3
  have hC : hAngle w u v = circlePhi cR b3 + circlePhi cR b2 :=
    circle_hAngle_eq hcR_gt1 hw hu hv hwu_ne hvw_ne.symm hb3_0 hb3_π hb1_0 hb1_π hb2_0 hb2_π
      (by linarith) hmink_b3 (mink_comm w v ▸ hmink_b2) hmink_b1
  have hψ1 : (hAngle u v w + hAngle v w u - hAngle w u v) / 2 = circlePhi cR b1 := by linarith
  have hψ2 : (hAngle v w u + hAngle w u v - hAngle u v w) / 2 = circlePhi cR b2 := by linarith
  have hψ3 : (hAngle w u v + hAngle u v w - hAngle v w u) / 2 = circlePhi cR b3 := by linarith
  refine ⟨hcR0_le,
    ⟨hψ1 ▸ hp1.1, hψ1 ▸ hp1.2.2.2.2.1, hψ1 ▸ hp1.2.2.2.2.2.1⟩,
    ⟨hψ2 ▸ hp2.1, hψ2 ▸ hp2.2.2.2.2.1, hψ2 ▸ hp2.2.2.2.2.2.1⟩,
    ⟨hψ3 ▸ hp3.1, hψ3 ▸ hp3.2.2.2.2.1, hψ3 ▸ hp3.2.2.2.2.2.1⟩,
    ?_, ?_, ?_, ?_⟩
  · rw [hψ1, hψ2, hψ3, hp1.2.2.2.2.2.2, hp2.2.2.2.2.2.2, hp3.2.2.2.2.2.2]
    linarith [hA, hB, hC, hsum_pi]
  · intro hle1 _
    rw [hψ1]
    have hlt_pi2 : b1 < π / 2 := by
      by_contra hge
      push Not at hge
      have hsum_le : b2 + b3 ≤ π / 2 := by linarith
      have hsb2_lt : sin b2 < sin b1 := by
        rw [show b1 = π - (b2 + b3) by linarith, sin_pi_sub]
        exact strictMonoOn_sin ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
          ⟨by linarith [pi_pos], hsum_le⟩ (by linarith)
      have hsq : sin b2 ^ 2 < sin b1 ^ 2 := (sq_lt_sq₀ hsb2.le hsb1.le).2 hsb2_lt
      rw [hmink_b1, hmink_b2] at hle1
      nlinarith only [hle1, hsq, hcR2]
    dsimp [circlePhi]
    exact arctan_pos.mpr (div_pos (cos_pos_of_mem_Ioo ⟨by linarith, hlt_pi2⟩) (by positivity))
  · rw [hψ1]
    have hdO : det3 ⟨0, 0, 1⟩ u v = 2 * (cR ^ 2 - 1) * sin b1 * cos b1 := by
      dsimp [det3]; rw [hdc1.2, sin_two_mul]; ring
    rw [hdO]
    dsimp [circlePhi]
    rw [arctan_pos]
    have hp : 0 < 2 * (cR ^ 2 - 1) * sin b1 := mul_pos (mul_pos (by norm_num) (by linarith)) hsb1
    constructor
    · intro h
      exact div_pos (by nlinarith only [h, hp]) (by positivity)
    · intro h
      have hcb : 0 < cos b1 := (div_pos_iff_of_pos_right (by positivity)).mp h
      nlinarith only [hcb, hp]
  · rw [hψ1]
    have hdO : det3 ⟨0, 0, 1⟩ u v = 2 * (cR ^ 2 - 1) * sin b1 * cos b1 := by
      dsimp [det3]; rw [hdc1.2, sin_two_mul]; ring
    rw [hdO]
    dsimp [circlePhi]
    rw [arctan_eq_zero_iff]
    have hp1' : 2 * (cR ^ 2 - 1) * sin b1 ≠ 0 := (mul_pos (mul_pos (by norm_num) (by linarith)) hsb1).ne'
    have hp2' : cR * sin b1 ≠ 0 := by positivity
    simp [mul_eq_zero, div_eq_zero_iff, hp1', hp2']

lemma tri_circumcenter_decomp {d : ℝ} {u v w O : Vec3} (hd : 0 < d)
    (hu : isHPoint u) (hv : isHPoint v) (hw : isHPoint w) (hO : isHPoint O)
    (hor : 0 < det3 u v w)
    (hOu : mink O u = mink O v) (hOv : mink O v = mink O w)
    (huv_d : cosh d ≤ mink u v) (hvw_d : cosh d ≤ mink v w) (hwu_d : cosh d ≤ mink w u) :
    let A := hAngle u v w
    let B := hAngle v w u
    let C := hAngle w u v
    let ψ_uv := (A + B - C) / 2
    let ψ_vw := (B + C - A) / 2
    let ψ_wu := (C + A - B) / 2
    let h_uv := hDist u v / 2
    let h_vw := hDist v w / 2
    let h_wu := hDist w u / 2
    cR0 d ≤ mink O u ∧
    (|ψ_uv| < π / 2 ∧ |cosh h_uv * sin ψ_uv| < 1 ∧
      cosh h_uv * cos ψ_uv / sqrt (1 - (cosh h_uv * sin ψ_uv) ^ 2) = mink O u) ∧
    (|ψ_vw| < π / 2 ∧ |cosh h_vw * sin ψ_vw| < 1 ∧
      cosh h_vw * cos ψ_vw / sqrt (1 - (cosh h_vw * sin ψ_vw) ^ 2) = mink O u) ∧
    (|ψ_wu| < π / 2 ∧ |cosh h_wu * sin ψ_wu| < 1 ∧
      cosh h_wu * cos ψ_wu / sqrt (1 - (cosh h_wu * sin ψ_wu) ^ 2) = mink O u) ∧
    π - (A + B + C) = 2 * (T h_uv ψ_uv + T h_vw ψ_vw + T h_wu ψ_wu) ∧
    (mink u v ≤ mink v w → mink u v ≤ mink w u → 0 < ψ_uv) ∧
    (0 < det3 O u v ↔ 0 < ψ_uv) ∧
    (det3 O u v = 0 ↔ ψ_uv = 0) := by
  have hc1 : 1 < cosh d := one_lt_cosh_of_pos hd
  have huv_ne : u ≠ v := fun h => by subst h; rw [mink_self hu] at huv_d; linarith
  have hvw_ne : v ≠ w := fun h => by subst h; rw [mink_self hv] at hvw_d; linarith
  have hwu_ne : w ≠ u := fun h => by subst h; rw [mink_self hw] at hwu_d; linarith
  have hu' := isHPoint_boost hO hu
  have hv' := isHPoint_boost hO hv
  have hw' := isHPoint_boost hO hw
  have hmuv : mink (boost O u) (boost O v) = mink u v := mink_boost hO u v
  have hmvw : mink (boost O v) (boost O w) = mink v w := mink_boost hO v w
  have hmwu : mink (boost O w) (boost O u) = mink w u := mink_boost hO w u
  have hA : hAngle (boost O u) (boost O v) (boost O w) = hAngle u v w :=
    hAngle_eq_of_mink hu hv hw hu' hv' hw' huv_ne hwu_ne.symm hmuv
      (mink_comm _ _ ▸ mink_comm u w ▸ hmwu) hmvw
  have hB : hAngle (boost O v) (boost O w) (boost O u) = hAngle v w u :=
    hAngle_eq_of_mink hv hw hu hv' hw' hu' hvw_ne huv_ne.symm hmvw
      (mink_comm _ _ ▸ mink_comm v u ▸ hmuv) hmwu
  have hC : hAngle (boost O w) (boost O u) (boost O v) = hAngle w u v :=
    hAngle_eq_of_mink hw hu hv hw' hu' hv' hwu_ne hvw_ne.symm hmwu
      (mink_comm _ _ ▸ mink_comm w v ▸ hmvw) hmuv
  have hd1 : hDist (boost O u) (boost O v) = hDist u v := by dsimp [hDist]; rw [hmuv]
  have hd2 : hDist (boost O v) (boost O w) = hDist v w := by dsimp [hDist]; rw [hmvw]
  have hd3 : hDist (boost O w) (boost O u) = hDist w u := by dsimp [hDist]; rw [hmwu]
  have hdetO : det3 ⟨0, 0, 1⟩ (boost O u) (boost O v) = det3 O u v := by
    rw [← boost_self hO]; exact det3_boost hO O u v
  have horig := tri_circumcenter_decomp_origin (cR := mink O u) hd hu' hv' hw'
    (by rw [det3_boost hO]; exact hor) rfl hOu.symm (hOu.trans hOv).symm
    (hmuv.symm ▸ huv_d) (hmvw.symm ▸ hvw_d) (hmwu.symm ▸ hwu_d)
  dsimp only at horig ⊢
  rw [hA, hB, hC, hd1, hd2, hd3, hmuv, hmvw, hmwu, hdetO] at horig
  exact horig

/-- Rotation in the (x, y) plane preserving H^2, mink, and det3. -/
def rotXY (c s : ℝ) (v : Vec3) : Vec3 :=
  ⟨c * v.x - s * v.y, s * v.x + c * v.y, v.t⟩

lemma mink_rotXY {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (u v : Vec3) :
    mink (rotXY c s u) (rotXY c s v) = mink u v := by
  dsimp [mink, rotXY]
  linear_combination -(u.x * v.x + u.y * v.y) * hcs

lemma isHPoint_rotXY {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) {u : Vec3} (hu : isHPoint u) :
    isHPoint (rotXY c s u) := by
  refine ⟨hu.1, ?_⟩
  have := mink_rotXY hcs u u
  dsimp [mink] at this
  linear_combination this + hu.2

lemma det3_rotXY {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (u v w : Vec3) :
    det3 (rotXY c s u) (rotXY c s v) (rotXY c s w) = det3 u v w := by
  dsimp [det3, rotXY]
  linear_combination
    (u.t * (v.x * w.y - v.y * w.x) - u.x * (v.t * w.y - v.y * w.t) +
      u.y * (v.t * w.x - v.x * w.t)) * hcs

lemma tan_psi_of_bisector {hh ψ y t : ℝ} (hhh : 0 < hh) (ht : 1 ≤ t) (hyt : t ^ 2 - y ^ 2 = 1)
    (hψ_lt : |ψ| < π / 2) (hb : |cosh hh * sin ψ| < 1)
    (hR : cosh hh * cos ψ / sqrt (1 - (cosh hh * sin ψ) ^ 2) = t * cosh hh)
    (hpos : 0 < y ↔ 0 < ψ) (hzero : y = 0 ↔ ψ = 0) :
    tan ψ = y / (t * sinh hh) := by
  have hsh_pos : 0 < sinh hh := sinh_pos_iff.2 hhh
  have hch_pos : 0 < cosh hh := cosh_pos hh
  have hch_gt1 : 1 < cosh hh := one_lt_cosh_of_pos hhh
  have ht_pos : 0 < t := by linarith
  have h1m : 0 < 1 - (cosh hh * sin ψ) ^ 2 := by
    have := abs_lt.mp hb; nlinarith only [this.1, this.2]
  have hcos_pos : 0 < cos ψ := cos_pos_of_mem_Ioo (abs_lt.mp hψ_lt)
  have hsq_R := congrArg (· ^ 2) hR
  rw [div_pow, sq_sqrt h1m.le] at hsq_R
  have hcross : (cosh hh * cos ψ) ^ 2 = (t * cosh hh) ^ 2 * (1 - (cosh hh * sin ψ) ^ 2) :=
    (div_eq_iff h1m.ne').mp hsq_R
  have hcross' : cos ψ ^ 2 = t ^ 2 * (1 - cosh hh ^ 2 * sin ψ ^ 2) := by
    apply mul_left_cancel₀ (sq_pos_of_pos hch_pos).ne'
    linear_combination hcross
  have hsc : sin ψ ^ 2 + cos ψ ^ 2 = 1 := sin_sq_add_cos_sq ψ
  have hsin_eq : sin ψ ^ 2 * (t ^ 2 * cosh hh ^ 2 - 1) = t ^ 2 - 1 := by
    linear_combination hcross' - hsc
  have hsh2 : sinh hh ^ 2 = cosh hh ^ 2 - 1 := by linarith [cosh_sq_sub_sinh_sq hh]
  have hcos_eq : cos ψ ^ 2 * (t ^ 2 * cosh hh ^ 2 - 1) = t ^ 2 * sinh hh ^ 2 := by
    rw [hsh2]
    linear_combination (t ^ 2 * cosh hh ^ 2 - 1) * hsc - hsin_eq
  have hfac0 : t ^ 2 * cosh hh ^ 2 - 1 ≠ 0 := by
    have h1 : 1 ≤ t ^ 2 := by nlinarith only [ht]
    have h2 : 1 < cosh hh ^ 2 := by nlinarith only [hch_gt1]
    nlinarith only [h1, h2]
  have htan_sq : tan ψ ^ 2 = (y / (t * sinh hh)) ^ 2 := by
    rw [tan_eq_sin_div_cos, div_pow, div_pow, show y ^ 2 = t ^ 2 - 1 by linarith]
    field_simp [hcos_pos.ne', ht_pos.ne', hsh_pos.ne']
    apply mul_right_cancel₀ hfac0
    linear_combination (t ^ 2 * sinh hh ^ 2) * hsin_eq - (t ^ 2 - 1) * hcos_eq
  rcases lt_trichotomy 0 y with hy | hy | hy
  · have hψ_pos : 0 < ψ := hpos.mp hy
    have ht_pos' : 0 < tan ψ := tan_pos_of_pos_of_lt_pi_div_two hψ_pos (abs_lt.mp hψ_lt).2
    have hr_pos : 0 < y / (t * sinh hh) := div_pos hy (mul_pos ht_pos hsh_pos)
    nlinarith only [htan_sq, ht_pos', hr_pos]
  · have hψ_z : ψ = 0 := hzero.mp hy.symm
    rw [hψ_z, tan_zero, ← hy, zero_div]
  · have hψ_neg : ψ < 0 := by
      have hnp : ¬ 0 < ψ := fun h => by linarith [hpos.mpr h]
      have hnz : ψ ≠ 0 := fun h => by linarith [hzero.mpr h]
      exact lt_of_le_of_ne (not_lt.mp hnp) hnz
    have ht_neg : tan ψ < 0 := by
      have := tan_pos_of_pos_of_lt_pi_div_two (show 0 < -ψ by linarith) (by linarith [(abs_lt.mp hψ_lt).1])
      rw [tan_neg] at this; linarith
    have hr_neg : y / (t * sinh hh) < 0 := div_neg_of_neg_of_pos hy (mul_pos ht_pos hsh_pos)
    nlinarith only [htan_sq, ht_neg, hr_neg]

/-- Adjacent Delaunay triangles satisfy psi1 + psi2 >= 0. -/
lemma delaunay_psi_sum_nonneg {d : ℝ} {u v w1 w2 O1 O2 : Vec3} (hd : 0 < d)
    (hu : isHPoint u) (hv : isHPoint v) (hw1 : isHPoint w1) (hw2 : isHPoint w2)
    (hO1 : isHPoint O1) (hO2 : isHPoint O2)
    (hor1 : 0 < det3 u v w1) (hor2 : 0 < det3 v u w2)
    (hO1u : mink O1 u = mink O1 v) (hO1v : mink O1 v = mink O1 w1)
    (hO2v : mink O2 v = mink O2 u) (hO2u : mink O2 u = mink O2 w2)
    (hdel : mink O1 u ≤ mink O1 w2)
    (huv_d : cosh d ≤ mink u v) (hvw1_d : cosh d ≤ mink v w1) (hw1u_d : cosh d ≤ mink w1 u)
    (huw2_d : cosh d ≤ mink u w2) (hw2v_d : cosh d ≤ mink w2 v) :
    0 ≤ (hAngle u v w1 + hAngle v w1 u - hAngle w1 u v) / 2 +
        (hAngle v u w2 + hAngle u w2 v - hAngle w2 v u) / 2 := by
  have hd1 := tri_circumcenter_decomp hd hu hv hw1 hO1 hor1 hO1u hO1v huv_d hvw1_d hw1u_d
  have hd2 := tri_circumcenter_decomp hd hv hu hw2 hO2 hor2 hO2v hO2u
    (mink_comm u v ▸ huv_d) huw2_d hw2v_d
  set ψ1 := (hAngle u v w1 + hAngle v w1 u - hAngle w1 u v) / 2
  set ψ2 := (hAngle v u w2 + hAngle u w2 v - hAngle w2 v u) / 2
  set hh := hDist u v / 2
  have hh_pos : 0 < hh := half_pos (hDist_pos_of_ne hu hv (fun h => by
    subst h; rw [mink_self hu] at huv_d; linarith [one_lt_cosh_of_pos hd]))
  have hsh_pos : 0 < sinh hh := sinh_pos_iff.2 hh_pos
  have hch_pos : 0 < cosh hh := cosh_pos hh
  let m : Vec3 := ⟨(u.x + v.x) / (2 * cosh hh), (u.y + v.y) / (2 * cosh hh),
    (u.t + v.t) / (2 * cosh hh)⟩
  have hch2_eq : 2 * cosh hh ^ 2 = 1 + mink u v := by
    have h1 := cosh_half_sq (hDist u v)
    rw [cosh_hDist hu hv] at h1
    exact by
      have h2 : cosh hh ^ 2 = (1 + mink u v) / 2 := h1
      linarith
  have hm_hp : isHPoint m := by
    refine ⟨div_pos (by linarith [hu.1, hv.1]) (by positivity), ?_⟩
    dsimp [m]
    have hden : 2 * cosh hh ≠ 0 := by positivity
    field_simp [hden]
    have hmuv : u.t * v.t - u.x * v.x - u.y * v.y = mink u v := rfl
    linear_combination hu.2 + hv.2 + 2 * hmuv - 2 * hch2_eq
  have hmu : mink m u = cosh hh := by
    dsimp [m, mink]
    have hden : 2 * cosh hh ≠ 0 := by positivity
    have hmuv : u.t * v.t - u.x * v.x - u.y * v.y = mink u v := rfl
    field_simp [hden]
    linear_combination hu.2 + hmuv - hch2_eq
  have hmv : mink m v = cosh hh := by
    dsimp [m, mink]
    have hden : 2 * cosh hh ≠ 0 := by positivity
    have hmuv : u.t * v.t - u.x * v.x - u.y * v.y = mink u v := rfl
    field_simp [hden]
    linear_combination hv.2 + hmuv - hch2_eq
  let vb := boost m v
  have hvb : isHPoint vb := isHPoint_boost hm_hp hv
  have hvbt : vb.t = cosh hh := hmv
  have hvb_r2 : vb.x ^ 2 + vb.y ^ 2 = sinh hh ^ 2 := by
    have h1 := hvb.2; rw [hvbt] at h1
    linarith [cosh_sq_sub_sinh_sq hh]
  let c := vb.x / sinh hh
  let s := -vb.y / sinh hh
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]; field_simp [hsh_pos.ne']; linarith [hvb_r2]
  let f : Vec3 → Vec3 := fun p => rotXY c s (boost m p)
  have hf_mink : ∀ a b, mink (f a) (f b) = mink a b := fun a b => by
    dsimp [f]; rw [mink_rotXY hcs, mink_boost hm_hp]
  have hf_det : ∀ a b p, det3 (f a) (f b) (f p) = det3 a b p := fun a b p => by
    dsimp [f]; rw [det3_rotXY hcs, det3_boost hm_hp]
  have hf_hp : ∀ {a}, isHPoint a → isHPoint (f a) := fun ha =>
    isHPoint_rotXY hcs (isHPoint_boost hm_hp ha)
  have hfv : f v = ⟨sinh hh, 0, cosh hh⟩ := by
    apply Vec3.ext
    · dsimp [f, rotXY, c, s, vb]; field_simp [hsh_pos.ne']; linear_combination hvb_r2
    · dsimp [f, rotXY, c, s, vb]; field_simp [hsh_pos.ne']; ring
    · exact hvbt
  have hfu : f u = ⟨-sinh hh, 0, cosh hh⟩ := by
    have hfut : (f u).t = cosh hh := hmu
    have hmuv' : cosh hh * cosh hh - (f u).x * sinh hh = mink u v := by
      have hm := hf_mink u v
      rw [hfv] at hm
      change (f u).t * cosh hh - (f u).x * sinh hh - (f u).y * 0 = mink u v at hm
      rw [hfut] at hm
      linarith
    have hfx : (f u).x = -sinh hh := by
      have h1 : (f u).x * sinh hh = -(sinh hh ^ 2) := by
        linear_combination -hmuv' + hch2_eq - cosh_sq_sub_sinh_sq hh
      nlinarith only [h1, hsh_pos]
    have hfy : (f u).y = 0 := by
      have h2 := (hf_hp hu).2
      rw [hfut, hfx] at h2
      have : (f u).y ^ 2 = 0 := by linarith [cosh_sq_sub_sinh_sq hh, h2]
      exact sq_eq_zero_iff.mp this
    exact Vec3.ext hfx hfy hfut
  set O1' := f O1
  set O2' := f O2
  set w2' := f w2
  have hO1'_hp : isHPoint O1' := hf_hp hO1
  have hO2'_hp : isHPoint O2' := hf_hp hO2
  have hO1'x : O1'.x = 0 := by
    have h := hf_mink O1 u; have h' := hf_mink O1 v
    rw [hfu] at h; rw [hfv] at h'; dsimp [mink] at h h'
    change O1'.t * cosh hh - O1'.x * (-sinh hh) - O1'.y * 0 = mink O1 u at h
    change O1'.t * cosh hh - O1'.x * sinh hh - O1'.y * 0 = mink O1 v at h'
    nlinarith only [h, h', hO1u, hsh_pos]
  have hO2'x : O2'.x = 0 := by
    have h := hf_mink O2 u; have h' := hf_mink O2 v
    rw [hfu] at h; rw [hfv] at h'; dsimp [mink] at h h'
    change O2'.t * cosh hh - O2'.x * (-sinh hh) - O2'.y * 0 = mink O2 u at h
    change O2'.t * cosh hh - O2'.x * sinh hh - O2'.y * 0 = mink O2 v at h'
    nlinarith only [h, h', hO2v, hsh_pos]
  have hO1'u : mink O1 u = O1'.t * cosh hh := by
    rw [← hf_mink O1 u, hfu]; dsimp [mink]; rw [hO1'x]; ring
  have hO2'u : mink O2 u = O2'.t * cosh hh := by
    rw [← hf_mink O2 u, hfu]; dsimp [mink]; rw [hO2'x]; ring
  have hw2'y_neg : w2'.y < 0 := by
    have hd2' : det3 (f v) (f u) (f w2) = det3 v u w2 := hf_det v u w2
    rw [hfv, hfu] at hd2'; dsimp [det3] at hd2'
    change cosh hh * (-sinh hh * w2'.y - 0 * w2'.x) - sinh hh * (cosh hh * w2'.y - 0 * w2'.t) +
      0 * (cosh hh * w2'.x - -sinh hh * w2'.t) = det3 v u w2 at hd2'
    have hp : 0 < 2 * sinh hh * cosh hh := by positivity
    nlinarith only [hd2', hor2, hp]
  have hslope_le : O2'.y / O2'.t ≤ O1'.y / O1'.t := by
    have h1 : O1'.t * cosh hh ≤ O1'.t * w2'.t - O1'.y * w2'.y := by
      have hm : O1'.t * w2'.t - O1'.y * w2'.y = mink O1 w2 := by
        rw [← hf_mink O1 w2]
        change O1'.t * w2'.t - O1'.y * w2'.y = O1'.t * w2'.t - O1'.x * w2'.x - O1'.y * w2'.y
        rw [hO1'x]; ring
      linarith [hdel, hO1'u, hm]
    have h2 : O2'.t * cosh hh = O2'.t * w2'.t - O2'.y * w2'.y := by
      have hm : O2'.t * w2'.t - O2'.y * w2'.y = mink O2 w2 := by
        rw [← hf_mink O2 w2]
        change O2'.t * w2'.t - O2'.y * w2'.y = O2'.t * w2'.t - O2'.x * w2'.x - O2'.y * w2'.y
        rw [hO2'x]; ring
      linarith [hO2u, hO2'u, hm]
    have h1' : cosh hh ≤ w2'.t - (O1'.y / O1'.t) * w2'.y := by
      have ht := hO1'_hp.1
      have hdiv := (div_le_div_iff_of_pos_right ht).mpr h1
      rw [mul_div_cancel_left₀ _ ht.ne', sub_div, mul_div_cancel_left₀ _ ht.ne',
        ← div_mul_eq_mul_div] at hdiv
      exact hdiv
    have h2' : cosh hh = w2'.t - (O2'.y / O2'.t) * w2'.y := by
      have ht := hO2'_hp.1
      have hdiv : O2'.t * cosh hh / O2'.t = (O2'.t * w2'.t - O2'.y * w2'.y) / O2'.t :=
        congrArg (· / O2'.t) h2
      rw [mul_div_cancel_left₀ _ ht.ne', sub_div, mul_div_cancel_left₀ _ ht.ne',
        ← div_mul_eq_mul_div] at hdiv
      exact hdiv
    nlinarith only [h1', h2', hw2'y_neg]
  have hdO1 : det3 O1 u v = 2 * sinh hh * cosh hh * O1'.y := by
    rw [← hf_det O1 u v, hfu, hfv]; dsimp [det3]; rw [hO1'x]; ring
  have hdO2 : det3 O2 v u = 2 * sinh hh * cosh hh * (-O2'.y) := by
    rw [← hf_det O2 v u, hfv, hfu]; dsimp [det3]; rw [hO2'x]; ring
  have h2shch : 0 < 2 * sinh hh * cosh hh := by positivity
  have htan1 : tan ψ1 = O1'.y / (O1'.t * sinh hh) := by
    apply tan_psi_of_bisector hh_pos (isHPoint_t_ge_one hO1'_hp)
      (by have := hO1'_hp.2; rw [hO1'x] at this; linarith)
      hd1.2.1.1 hd1.2.1.2.1 (hO1'u ▸ hd1.2.1.2.2)
    · rw [← hd1.2.2.2.2.2.2.1, hdO1]
      exact ⟨fun h => mul_pos h2shch h, fun h => by nlinarith only [h, h2shch]⟩
    · rw [← hd1.2.2.2.2.2.2.2, hdO1]
      simp [mul_eq_zero, h2shch.ne']
  have hhv : hDist v u / 2 = hh := by dsimp [hh, hDist]; rw [mink_comm]
  have htan2 : tan ψ2 = -O2'.y / (O2'.t * sinh hh) := by
    apply tan_psi_of_bisector hh_pos (isHPoint_t_ge_one hO2'_hp)
      (by have := hO2'_hp.2; rw [hO2'x] at this; linarith)
      hd2.2.1.1 (hhv ▸ hd2.2.1.2.1) (by
        have hR := hd2.2.1.2.2
        rw [hhv, hO2v, hO2'u] at hR
        exact hR)
    · rw [← hd2.2.2.2.2.2.2.1, hdO2]
      exact ⟨fun h => mul_pos h2shch h, fun h => by nlinarith only [h, h2shch]⟩
    · rw [← hd2.2.2.2.2.2.2.2, hdO2]
      simp [mul_eq_zero, h2shch.ne']
  have htan_le : tan (-ψ2) ≤ tan ψ1 := by
    rw [tan_neg, htan1, htan2, neg_div, neg_neg, ← div_div, ← div_div]
    exact div_le_div_of_nonneg_right hslope_le hsh_pos.le
  have hle_psi : -ψ2 ≤ ψ1 := by
    have h1 : -(π / 2) < ψ1 ∧ ψ1 < π / 2 := abs_lt.mp hd1.2.1.1
    have h2 : -(π / 2) < ψ2 ∧ ψ2 < π / 2 := abs_lt.mp hd2.2.1.1
    exact (strictMonoOn_tan.le_iff_le ⟨by linarith, by linarith⟩ ⟨h1.1, h1.2⟩).1 htan_le
  linarith

/-! ## Part 5A: 2D Triangulations and Sweep-line Existence -/

def mkEdge {n : ℕ} (u v : Fin n) : Fin n × Fin n :=
  if u ≤ v then (u, v) else (v, u)

lemma mkEdge_symm {n : ℕ} (u v : Fin n) : mkEdge u v = mkEdge v u := by
  by_cases h1 : u ≤ v <;> by_cases h2 : v ≤ u
  · have : u = v := le_antisymm h1 h2; subst this; rfl
  · simp [mkEdge, h1, h2]
  · simp [mkEdge, h1, h2]
  · exfalso; exact h1 (le_of_not_ge h2)

lemma mkEdge_eq_iff {n : ℕ} {u v a b : Fin n} :
    mkEdge u v = mkEdge a b ↔ (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
  by_cases h1 : u ≤ v <;> by_cases h2 : a ≤ b
  · simp only [mkEdge, h1, h2, ↓reduceIte, Prod.mk.injEq, Fin.ext_iff]
    have h1' : u.val ≤ v.val := h1
    have h2' : a.val ≤ b.val := h2
    omega
  · simp only [mkEdge, h1, h2, ↓reduceIte, Prod.mk.injEq, Fin.ext_iff]
    have h1' : u.val ≤ v.val := h1
    have h2' : b.val < a.val := Fin.lt_def.mp (lt_of_not_ge h2)
    omega
  · simp only [mkEdge, h1, h2, ↓reduceIte, Prod.mk.injEq, Fin.ext_iff]
    have h1' : v.val < u.val := Fin.lt_def.mp (lt_of_not_ge h1)
    have h2' : a.val ≤ b.val := h2
    omega
  · simp only [mkEdge, h1, h2, ↓reduceIte, Prod.mk.injEq, Fin.ext_iff]
    have h1' : v.val < u.val := Fin.lt_def.mp (lt_of_not_ge h1)
    have h2' : b.val < a.val := Fin.lt_def.mp (lt_of_not_ge h2)
    omega

def mkTri {n : ℕ} (i j k : Fin n) : Fin n × Fin n × Fin n :=
  if i ≤ j ∧ i ≤ k then (i, j, k)
  else if j ≤ k then (j, k, i)
  else (k, i, j)

def triDirEdges {n : ℕ} (t : Fin n × Fin n × Fin n) : Finset (Fin n × Fin n) :=
  {(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)}

def triEdges {n : ℕ} (t : Fin n × Fin n × Fin n) : Finset (Fin n × Fin n) :=
  {mkEdge t.1 t.2.1, mkEdge t.2.1 t.2.2, mkEdge t.2.2 t.1}

def edgesOf {n : ℕ} (tris : Finset (Fin n × Fin n × Fin n)) : Finset (Fin n × Fin n) :=
  tris.biUnion triEdges

def dirEdgesOf {n : ℕ} (tris : Finset (Fin n × Fin n × Fin n)) : Finset (Fin n × Fin n) :=
  tris.biUnion triDirEdges

def hullDirEdges {n : ℕ} (tris : Finset (Fin n × Fin n × Fin n)) : Finset (Fin n × Fin n) :=
  (dirEdgesOf tris).filter (fun e => (e.2, e.1) ∉ dirEdgesOf tris)

def dualAdj {n : ℕ} (tris : Finset (Fin n × Fin n × Fin n))
    (t₁ t₂ : Fin n × Fin n × Fin n) : Prop :=
  t₁ ∈ tris ∧ t₂ ∈ tris ∧ ∃ e : Fin n × Fin n, e ∈ triDirEdges t₁ ∧ (e.2, e.1) ∈ triDirEdges t₂

lemma orient_cyc (a b c : ℝ × ℝ) : orient a b c = orient b c a := by
  dsimp [orient]; ring

lemma orient_swap (a b c : ℝ × ℝ) : orient a c b = -orient a b c := by
  dsimp [orient]; ring

lemma orient_self_left (a b : ℝ × ℝ) : orient a a b = 0 := by
  dsimp [orient]; ring

lemma orient_self_right (a b : ℝ × ℝ) : orient a b b = 0 := by
  dsimp [orient]; ring

lemma orient_self_outer (a b : ℝ × ℝ) : orient a b a = 0 := by
  dsimp [orient]; ring

lemma orient_bary_sum (a b c x : ℝ × ℝ) :
    orient x b c + orient a x c + orient a b x = orient a b c := by
  dsimp [orient]; ring

lemma orient_linear_right (a b p q : ℝ × ℝ) (s t : ℝ) :
    orient a b (s * p.1 + t * q.1, s * p.2 + t * q.2) =
      s * orient a b p + t * orient a b q + (1 - s - t) * orient a b (0, 0) := by
  dsimp [orient]; ring

lemma orient_convex_right (a b p q : ℝ × ℝ) (t : ℝ) :
    orient a b ((1 - t) * p.1 + t * q.1, (1 - t) * p.2 + t * q.2) =
      (1 - t) * orient a b p + t * orient a b q := by
  dsimp [orient]; ring

lemma orient_sum_right {ι : Type*} (s : Finset ι) (a b : ℝ × ℝ) (w : ι → ℝ)
    (P : ι → ℝ × ℝ) (hw : ∑ i ∈ s, w i = 1) :
    orient a b (∑ i ∈ s, w i * (P i).1, ∑ i ∈ s, w i * (P i).2) =
      ∑ i ∈ s, w i * orient a b (P i) := by
  dsimp [orient]
  have h1 : (∑ i ∈ s, w i * (P i).1) - a.1 = ∑ i ∈ s, w i * ((P i).1 - a.1) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul]
  have h2 : (∑ i ∈ s, w i * (P i).2) - a.2 = ∑ i ∈ s, w i * ((P i).2 - a.2) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul]
  rw [h1, h2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma orient_cramer (a b c x : ℝ × ℝ) :
    orient a b c * x.1 = orient x b c * a.1 + orient a x c * b.1 + orient a b x * c.1 ∧
    orient a b c * x.2 = orient x b c * a.2 + orient a x c * b.2 + orient a b x * c.2 := by
  dsimp [orient]; constructor <;> ring

lemma orient_quad_sum (a b c d : ℝ × ℝ) :
    orient a b c + orient c d a = orient a b d + orient b c d := by
  dsimp [orient]; ring

lemma mkTri_canon {n : ℕ} {Q : Fin n → ℝ × ℝ} {i j k : Fin n}
    (hor : 0 < orient (Q i) (Q j) (Q k)) :
    let t := mkTri i j k
    t.1 < t.2.1 ∧ t.1 < t.2.2 ∧ 0 < orient (Q t.1) (Q t.2.1) (Q t.2.2) := by
  have hij : i ≠ j := fun h => by subst h; rw [orient_self_left] at hor; linarith
  have hjk : j ≠ k := fun h => by subst h; rw [orient_self_right] at hor; linarith
  have hki : k ≠ i := fun h => by subst h; rw [orient_self_outer] at hor; linarith
  dsimp [mkTri]
  split_ifs with h1 h2
  · exact ⟨lt_of_le_of_ne h1.1 hij, lt_of_le_of_ne h1.2 hki.symm, hor⟩
  · have hji : j < i := by
      rcases lt_or_ge j i with h | h
      · exact h
      · exfalso; exact h1 ⟨h, h.trans h2⟩
    exact ⟨lt_of_le_of_ne h2 hjk, hji, by rwa [← orient_cyc]⟩
  · have hkj : k < j := lt_of_not_ge h2
    have hki' : k < i := by
      rcases lt_or_ge k i with h | h
      · exact h
      · exfalso; exact h1 ⟨lt_of_le_of_lt h hkj |> le_of_lt, h⟩
    exact ⟨hki', hkj, by rw [orient_cyc]; exact hor⟩

lemma triDirEdges_mkTri {n : ℕ} (i j k : Fin n) :
    triDirEdges (mkTri i j k) = {(i, j), (j, k), (k, i)} := by
  dsimp [mkTri, triDirEdges]
  split_ifs <;> ext x <;> simp <;> tauto

lemma triEdges_mkTri {n : ℕ} (i j k : Fin n) :
    triEdges (mkTri i j k) = {mkEdge i j, mkEdge j k, mkEdge k i} := by
  dsimp [mkTri, triEdges]
  split_ifs <;> ext x <;> simp <;> tauto

def triClosed {n : ℕ} (Q : Fin n → ℝ × ℝ) (t : Fin n × Fin n × Fin n) : Set (ℝ × ℝ) :=
  {x | 0 ≤ orient x (Q t.2.1) (Q t.2.2) ∧
       0 ≤ orient (Q t.1) x (Q t.2.2) ∧
       0 ≤ orient (Q t.1) (Q t.2.1) x}

def triOpen {n : ℕ} (Q : Fin n → ℝ × ℝ) (t : Fin n × Fin n × Fin n) : Set (ℝ × ℝ) :=
  {x | 0 < orient x (Q t.2.1) (Q t.2.2) ∧
       0 < orient (Q t.1) x (Q t.2.2) ∧
       0 < orient (Q t.1) (Q t.2.1) x}

lemma triClosed_mkTri {n : ℕ} (Q : Fin n → ℝ × ℝ) (i j k : Fin n) :
    triClosed Q (mkTri i j k) =
      {x | 0 ≤ orient x (Q j) (Q k) ∧ 0 ≤ orient (Q i) x (Q k) ∧ 0 ≤ orient (Q i) (Q j) x} := by
  by_cases h1 : i ≤ j ∧ i ≤ k
  · simp [mkTri, h1, triClosed]
  · by_cases h2 : j ≤ k
    · simp only [mkTri, h1, h2, ↓reduceIte, triClosed]
      ext x; simp only [Set.mem_ofPred_eq]
      rw [show orient x (Q k) (Q i) = orient (Q i) x (Q k) from (orient_cyc _ _ _).symm,
          show orient (Q j) x (Q i) = orient (Q i) (Q j) x from (orient_cyc _ _ _).symm,
          show orient (Q j) (Q k) x = orient x (Q j) (Q k) from (orient_cyc _ _ _).symm]
      tauto
    · simp only [mkTri, h1, h2, ↓reduceIte, triClosed]
      ext x; simp only [Set.mem_ofPred_eq]
      rw [show orient x (Q i) (Q j) = orient (Q i) (Q j) x from orient_cyc _ _ _,
          show orient (Q k) x (Q j) = orient x (Q j) (Q k) from orient_cyc _ _ _,
          show orient (Q k) (Q i) x = orient (Q i) x (Q k) from orient_cyc _ _ _]
      tauto

lemma triOpen_mkTri {n : ℕ} (Q : Fin n → ℝ × ℝ) (i j k : Fin n) :
    triOpen Q (mkTri i j k) =
      {x | 0 < orient x (Q j) (Q k) ∧ 0 < orient (Q i) x (Q k) ∧ 0 < orient (Q i) (Q j) x} := by
  by_cases h1 : i ≤ j ∧ i ≤ k
  · simp [mkTri, h1, triOpen]
  · by_cases h2 : j ≤ k
    · simp only [mkTri, h1, h2, ↓reduceIte, triOpen]
      ext x; simp only [Set.mem_ofPred_eq]
      rw [show orient x (Q k) (Q i) = orient (Q i) x (Q k) from (orient_cyc _ _ _).symm,
          show orient (Q j) x (Q i) = orient (Q i) (Q j) x from (orient_cyc _ _ _).symm,
          show orient (Q j) (Q k) x = orient x (Q j) (Q k) from (orient_cyc _ _ _).symm]
      tauto
    · simp only [mkTri, h1, h2, ↓reduceIte, triOpen]
      ext x; simp only [Set.mem_ofPred_eq]
      rw [show orient x (Q i) (Q j) = orient (Q i) (Q j) x from orient_cyc _ _ _,
          show orient (Q k) x (Q j) = orient x (Q j) (Q k) from orient_cyc _ _ _,
          show orient (Q k) (Q i) x = orient (Q i) x (Q k) from orient_cyc _ _ _]
      tauto

def inConv {n : ℕ} (Q : Fin n → ℝ × ℝ) (x : ℝ × ℝ) : Prop :=
  ∃ w : Fin n → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
    (∑ i, w i * (Q i).1 = x.1) ∧ (∑ i, w i * (Q i).2 = x.2)

lemma mem_inConv_pt {n : ℕ} (Q : Fin n → ℝ × ℝ) (i : Fin n) : inConv Q (Q i) := by
  refine ⟨fun j => if j = i then 1 else 0, fun j => by dsimp only; split_ifs <;> norm_num, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp

lemma inConv_convex {n : ℕ} {Q : Fin n → ℝ × ℝ} {x y : ℝ × ℝ} {t : ℝ}
    (hx : inConv Q x) (hy : inConv Q y) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    inConv Q ((1 - t) * x.1 + t * y.1, (1 - t) * x.2 + t * y.2) := by
  obtain ⟨wx, hwx0, hwx1, hwx_x, hwx_y⟩ := hx
  obtain ⟨wy, hwy0, hwy1, hwy_x, hwy_y⟩ := hy
  refine ⟨fun i => (1 - t) * wx i + t * wy i, fun i => by nlinarith [hwx0 i, hwy0 i], ?_, ?_, ?_⟩
  · simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hwx1, hwy1]; ring
  · simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, hwx_x, hwy_x]
  · simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, hwx_y, hwy_y]

lemma orient_nonneg_of_inConv {n : ℕ} {Q : Fin n → ℝ × ℝ} {a b x : ℝ × ℝ}
    (hall : ∀ i : Fin n, 0 ≤ orient a b (Q i)) (hx : inConv Q x) :
    0 ≤ orient a b x := by
  obtain ⟨w, hw0, hw1, hx1, hx2⟩ := hx
  have h := orient_sum_right Finset.univ a b w Q hw1
  rw [hx1, hx2] at h
  rw [h]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (hall i)

lemma triClosed_subset_inConv {n : ℕ} {Q : Fin n → ℝ × ℝ} {t : Fin n × Fin n × Fin n}
    (hor : 0 < orient (Q t.1) (Q t.2.1) (Q t.2.2)) {x : ℝ × ℝ} (hx : x ∈ triClosed Q t) :
    inConv Q x := by
  set D := orient (Q t.1) (Q t.2.1) (Q t.2.2)
  let c1 := orient x (Q t.2.1) (Q t.2.2) / D
  let c2 := orient (Q t.1) x (Q t.2.2) / D
  let c3 := orient (Q t.1) (Q t.2.1) x / D
  have hc1 : 0 ≤ c1 := div_nonneg hx.1 hor.le
  have hc2 : 0 ≤ c2 := div_nonneg hx.2.1 hor.le
  have hc3 : 0 ≤ c3 := div_nonneg hx.2.2 hor.le
  have hsum : c1 + c2 + c3 = 1 := by
    dsimp [c1, c2, c3, D]
    rw [← add_div, ← add_div, orient_bary_sum, div_self hor.ne']
  have hcr := orient_cramer (Q t.1) (Q t.2.1) (Q t.2.2) x
  have hx1 : c1 * (Q t.1).1 + c2 * (Q t.2.1).1 + c3 * (Q t.2.2).1 = x.1 := by
    dsimp [c1, c2, c3, D]
    have hD : orient (Q t.1) (Q t.2.1) (Q t.2.2) ≠ 0 := hor.ne'
    field_simp [hD]
    linarith [hcr.1]
  have hx2 : c1 * (Q t.1).2 + c2 * (Q t.2.1).2 + c3 * (Q t.2.2).2 = x.2 := by
    dsimp [c1, c2, c3, D]
    have hD : orient (Q t.1) (Q t.2.1) (Q t.2.2) ≠ 0 := hor.ne'
    field_simp [hD]
    linarith [hcr.2]
  refine ⟨fun i => (if i = t.1 then c1 else 0) + (if i = t.2.1 then c2 else 0) +
      (if i = t.2.2 then c3 else 0),
    fun i => by dsimp only; split_ifs <;> linarith, ?_, ?_, ?_⟩
  · simp [Finset.sum_add_distrib, hsum]
  · simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, hx1]
  · simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, hx2]

structure ValidTri {n : ℕ} (Q : Fin n → ℝ × ℝ) where
  tris : Finset (Fin n × Fin n × Fin n)
  canon : ∀ t ∈ tris, t.1 < t.2.1 ∧ t.1 < t.2.2 ∧ 0 < orient (Q t.1) (Q t.2.1) (Q t.2.2)
  cover : ∀ x, inConv Q x → ∃ t ∈ tris, x ∈ triClosed Q t
  disjoint_open : ∀ t₁ ∈ tris, ∀ t₂ ∈ tris, t₁ ≠ t₂ → Disjoint (triOpen Q t₁) (triOpen Q t₂)
  no_interior_pt : ∀ t ∈ tris, ∀ v : Fin n, Q v ∈ triClosed Q t → v = t.1 ∨ v = t.2.1 ∨ v = t.2.2
  edge_unique : ∀ d : Fin n × Fin n, ∀ t₁ ∈ tris, ∀ t₂ ∈ tris,
    d ∈ triDirEdges t₁ → d ∈ triDirEdges t₂ → t₁ = t₂
  euler : n + tris.card = (edgesOf tris).card + 1
  dual_conn : ∀ t₁ ∈ tris, ∀ t₂ ∈ tris, Relation.ReflTransGen (dualAdj tris) t₁ t₂
  hull_bd : ∀ e ∈ hullDirEdges tris, ∀ w : Fin n, 0 ≤ orient (Q e.1) (Q e.2) (Q w)
  hull_out : ∀ v : Fin n, ((hullDirEdges tris).filter (fun e => e.1 = v)).card ≤ 1
  hull_in : ∀ v : Fin n, ((hullDirEdges tris).filter (fun e => e.2 = v)).card ≤ 1
  hull_bal : ∀ v : Fin n, ((hullDirEdges tris).filter (fun e => e.1 = v)).card =
      ((hullDirEdges tris).filter (fun e => e.2 = v)).card

/-- Lexicographic strict order on R x R. -/
def lexLt (a b : ℝ × ℝ) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

lemma lexLt_trans {a b c : ℝ × ℝ} (h1 : lexLt a b) (h2 : lexLt b c) : lexLt a c := by
  rcases h1 with h1 | ⟨h1x, h1y⟩ <;> rcases h2 with h2 | ⟨h2x, h2y⟩
  · left; linarith
  · left; linarith
  · left; linarith
  · right; exact ⟨h1x.trans h2x, by linarith⟩

lemma lexLt_trichotomy (a b : ℝ × ℝ) : lexLt a b ∨ a = b ∨ lexLt b a := by
  rcases lt_trichotomy a.1 b.1 with hx | hx | hx
  · left; left; exact hx
  · rcases lt_trichotomy a.2 b.2 with hy | hy | hy
    · left; right; exact ⟨hx, hy⟩
    · right; left; exact Prod.ext hx hy
    · right; right; right; exact ⟨hx.symm, hy⟩
  · right; right; left; exact hx

lemma exists_sep_vec {m : ℕ} (P : Fin m → ℝ × ℝ) (q : ℝ × ℝ)
    (hlex : ∀ i : Fin m, lexLt (P i) q) :
    ∃ w : ℝ × ℝ, 0 < w.1 ^ 2 + w.2 ^ 2 ∧
      ∀ i : Fin m, 0 < (q.1 - (P i).1) * w.1 + (q.2 - (P i).2) * w.2 := by
  by_cases hm : m = 0
  · subst hm; exact ⟨(1, 0), by norm_num, fun i => Fin.elim0 i⟩
  · have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
    let B' : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m =>
      if (P i).1 < q.1 then (|(P i).2 - q.2| + 1) / (q.1 - (P i).1) else 0)
    refine ⟨(max B' 0 + 1, 1), by positivity, fun i => ?_⟩
    rcases hlex i with hx | ⟨hx, hy⟩
    · have hle : (|(P i).2 - q.2| + 1) / (q.1 - (P i).1) ≤ B' := by
        have := Finset.le_sup' (f := fun j : Fin m =>
          if (P j).1 < q.1 then (|(P j).2 - q.2| + 1) / (q.1 - (P j).1) else 0) (Finset.mem_univ i)
        simpa [hx] using this
      have hM : (|(P i).2 - q.2| + 1) / (q.1 - (P i).1) < max B' 0 + 1 := by
        linarith [le_max_left B' 0]
      have hmul := (div_lt_iff₀ (sub_pos.mpr hx)).mp hM
      have habs : (P i).2 - q.2 ≤ |(P i).2 - q.2| := le_abs_self _
      linarith
    · rw [hx, sub_self, zero_mul, zero_add, mul_one]; linarith

noncomputable def slope (q w p : ℝ × ℝ) : ℝ :=
  ((q.1 - p.1) * w.2 - (q.2 - p.2) * w.1) / ((q.1 - p.1) * w.1 + (q.2 - p.2) * w.2)

lemma slope_sub {q w u v : ℝ × ℝ}
    (hu : 0 < (q.1 - u.1) * w.1 + (q.2 - u.2) * w.2)
    (hv : 0 < (q.1 - v.1) * w.1 + (q.2 - v.2) * w.2) :
    slope q w v - slope q w u =
      -((w.1 ^ 2 + w.2 ^ 2) * orient u v q) /
        (((q.1 - u.1) * w.1 + (q.2 - u.2) * w.2) * ((q.1 - v.1) * w.1 + (q.2 - v.2) * w.2)) := by
  dsimp [slope, orient]
  rw [div_sub_div _ _ hv.ne' hu.ne', div_eq_div_iff (mul_ne_zero hv.ne' hu.ne') (mul_ne_zero hu.ne' hv.ne')]
  ring

lemma slope_lt_iff_orient {q w u v : ℝ × ℝ} (hw : 0 < w.1 ^ 2 + w.2 ^ 2)
    (hu : 0 < (q.1 - u.1) * w.1 + (q.2 - u.2) * w.2)
    (hv : 0 < (q.1 - v.1) * w.1 + (q.2 - v.2) * w.2) :
    slope q w u < slope q w v ↔ orient u v q < 0 := by
  rw [← sub_pos, slope_sub hu hv, div_pos_iff_of_pos_right (mul_pos hu hv)]
  constructor
  · intro h; nlinarith only [h, hw]
  · intro h; nlinarith only [h, hw]

lemma slope_le_iff_orient {q w u v : ℝ × ℝ} (hw : 0 < w.1 ^ 2 + w.2 ^ 2)
    (hu : 0 < (q.1 - u.1) * w.1 + (q.2 - u.2) * w.2)
    (hv : 0 < (q.1 - v.1) * w.1 + (q.2 - v.2) * w.2) :
    slope q w u ≤ slope q w v ↔ orient u v q ≤ 0 := by
  rw [← sub_nonneg, slope_sub hu hv, div_nonneg_iff]
  have hp : 0 < ((q.1 - u.1) * w.1 + (q.2 - u.2) * w.2) *
      ((q.1 - v.1) * w.1 + (q.2 - v.2) * w.2) := mul_pos hu hv
  constructor
  · rintro (⟨h, _⟩ | ⟨_, h⟩)
    · nlinarith only [h, hw]
    · linarith
  · intro h; left; exact ⟨by nlinarith only [h, hw], hp.le⟩

lemma local_min_global {u v w q z : ℝ × ℝ}
    (huv_w : 0 ≤ orient u v w)
    (huv_z : 0 ≤ orient u v z) (hvw_z : 0 ≤ orient v w z)
    (huv_q : 0 ≤ orient u v q) (hvw_q : orient v w q < 0)
    (hcol : orient u v w = 0 → ∃ t : ℝ, 0 < t ∧ (w.1 - v.1 = t * (v.1 - u.1) ∧ w.2 - v.2 = t * (v.2 - u.2))) :
    orient v z q ≤ 0 := by
  have hpos : 0 < orient u v w := by
    apply huv_w.lt_of_ne
    intro h0
    obtain ⟨t, ht, hwx, hwy⟩ := hcol h0.symm
    have hrel : orient v w q = t * orient u v q := by
      dsimp [orient]; linear_combination (q.2 - v.2) * hwx - (q.1 - v.1) * hwy
    nlinarith only [hrel, ht, huv_q, hvw_q]
  have hid' : orient u v w * orient v z q =
      orient u v z * orient v w q - orient v w z * orient u v q := by
    dsimp [orient]; ring
  nlinarith only [hid', hpos, huv_z, hvw_z, huv_q, hvw_q]

lemma local_max_global {u v w q z : ℝ × ℝ}
    (huv_w : 0 ≤ orient u v w)
    (huv_z : 0 ≤ orient u v z) (hvw_z : 0 ≤ orient v w z)
    (huv_q : orient u v q < 0) (hvw_q : 0 ≤ orient v w q)
    (hcol : orient u v w = 0 → ∃ t : ℝ, 0 < t ∧ (w.1 - v.1 = t * (v.1 - u.1) ∧ w.2 - v.2 = t * (v.2 - u.2))) :
    0 ≤ orient v z q := by
  have hpos : 0 < orient u v w := by
    apply huv_w.lt_of_ne
    intro h0
    obtain ⟨t, ht, hwx, hwy⟩ := hcol h0.symm
    have hrel : orient v w q = t * orient u v q := by
      dsimp [orient]; linear_combination (q.2 - v.2) * hwx - (q.1 - v.1) * hwy
    nlinarith only [hrel, ht, huv_q, hvw_q]
  have hid' : orient u v w * orient v z q =
      orient u v z * orient v w q - orient v w z * orient u v q := by
    dsimp [orient]; ring
  nlinarith only [hid', hpos, huv_z, hvw_z, huv_q, hvw_q]

/-- Helper: collinear three points with a ≠ b give c - b = t * (b - a). -/
lemma collinear_ratio {a b c : ℝ × ℝ} (hab : a ≠ b) (h0 : orient a b c = 0) :
    ∃ t : ℝ, c.1 - b.1 = t * (b.1 - a.1) ∧ c.2 - b.2 = t * (b.2 - a.2) := by
  dsimp [orient] at h0
  by_cases hx : b.1 - a.1 ≠ 0
  · refine ⟨(c.1 - b.1) / (b.1 - a.1), by field_simp [hx], ?_⟩
    field_simp [hx]
    linear_combination h0
  · push Not at hx
    have hy : b.2 - a.2 ≠ 0 := by
      intro hy
      exact hab (Prod.ext (by linarith) (by linarith))
    refine ⟨(c.2 - b.2) / (b.2 - a.2), ?_, by field_simp [hy]⟩
    have hcx : c.1 - a.1 = 0 := by
      have : (b.2 - a.2) * (c.1 - a.1) = 0 := by linear_combination -h0 + (c.2 - a.2) * hx
      exact (mul_eq_zero.mp this).resolve_left hy
    rw [hx, mul_zero]; linarith

lemma hull_collinear_pos {n : ℕ} {Q : Fin n → ℝ × ℝ} (hQ : Function.Injective Q)
    (D : ValidTri Q) {u v w : Fin n}
    (h1 : (u, v) ∈ hullDirEdges D.tris) (h2 : (v, w) ∈ hullDirEdges D.tris)
    (h0 : orient (Q u) (Q v) (Q w) = 0) :
    ∃ t : ℝ, 0 < t ∧ (Q w).1 - (Q v).1 = t * ((Q v).1 - (Q u).1) ∧
      (Q w).2 - (Q v).2 = t * ((Q v).2 - (Q u).2) := by
  have hmem1 : (u, v) ∈ dirEdgesOf D.tris := (Finset.mem_filter.mp h1).1
  obtain ⟨t₁, ht₁, he₁⟩ := Finset.mem_biUnion.mp hmem1
  have hcan := D.canon t₁ ht₁
  have huv_ne : u ≠ v := by
    simp only [triDirEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he₁
    rcases he₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hcan.1.ne
    · intro h; rw [h, orient_self_right] at hcan; linarith [hcan.2.2]
    · exact hcan.2.1.ne'
  have hvw_ne : v ≠ w := by
    have hmem2 : (v, w) ∈ dirEdgesOf D.tris := (Finset.mem_filter.mp h2).1
    obtain ⟨t₂, ht₂, he₂⟩ := Finset.mem_biUnion.mp hmem2
    have hcan2 := D.canon t₂ ht₂
    simp only [triDirEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he₂
    rcases he₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hcan2.1.ne
    · intro h; rw [h, orient_self_right] at hcan2; linarith [hcan2.2.2]
    · exact hcan2.2.1.ne'
  obtain ⟨t, htx, hty⟩ := collinear_ratio (fun h => huv_ne (hQ h)) h0
  have ht_ne : t ≠ 0 := by
    intro ht0; subst ht0
    have heq : Q w = Q v := Prod.ext (by linarith) (by linarith)
    exact hvw_ne (hQ heq).symm
  -- Find third vertex z of t₁ with orient (Q u) (Q v) (Q z) > 0
  have hz : ∃ z : Fin n, 0 < orient (Q u) (Q v) (Q z) := by
    simp only [triDirEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he₁
    rcases he₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨t₁.2.2, hcan.2.2⟩
    · exact ⟨t₁.1, by rw [← orient_cyc]; exact hcan.2.2⟩
    · exact ⟨t₁.2.1, by rw [orient_cyc]; exact hcan.2.2⟩
  obtain ⟨z, hzp⟩ := hz
  have hbd := D.hull_bd (v, w) h2 z
  have hrel : orient (Q v) (Q w) (Q z) = t * orient (Q u) (Q v) (Q z) := by
    dsimp [orient]; linear_combination ((Q z).2 - (Q v).2) * htx - ((Q z).1 - (Q v).1) * hty
  have ht_pos : 0 < t := by
    rcases lt_or_gt_of_ne ht_ne with hneg | hpos
    · exfalso; nlinarith only [hrel, hneg, hzp, hbd]
    · exact hpos
  exact ⟨t, ht_pos, htx, hty⟩

/-- Reflect a ValidTri across the x-axis (y ↦ -y), reversing triangle orientations. -/
noncomputable def ValidTri.reflectY {n : ℕ} {Q : Fin n → ℝ × ℝ}
    (D : ValidTri (fun i => ((Q i).1, -(Q i).2))) : ValidTri Q := by
  let Q' : Fin n → ℝ × ℝ := fun i => ((Q i).1, -(Q i).2)
  have hor_r : ∀ a b c : ℝ × ℝ, orient (a.1, -a.2) (b.1, -b.2) (c.1, -c.2) = -orient a b c := by
    intro a b c; dsimp [orient]; ring
  let flipT : Fin n × Fin n × Fin n → Fin n × Fin n × Fin n := fun t => mkTri t.1 t.2.2 t.2.1
  have hflip_inj : ∀ t₁ ∈ D.tris, ∀ t₂ ∈ D.tris, flipT t₁ = flipT t₂ → t₁ = t₂ := by
    intro t₁ ht₁ t₂ ht₂ heq
    have hdir : (t₁.2.1, t₁.1) ∈ triDirEdges (flipT t₁) := by
      dsimp [flipT]; rw [triDirEdges_mkTri]; simp
    rw [heq] at hdir
    dsimp [flipT] at hdir; rw [triDirEdges_mkTri] at hdir
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hdir
    have horig : (t₁.1, t₁.2.1) ∈ triDirEdges t₂ := by
      dsimp [triDirEdges]
      rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
    exact D.edge_unique (t₁.1, t₁.2.1) t₁ ht₁ t₂ ht₂ (by simp [triDirEdges]) horig
  let tris' := D.tris.image flipT
  have hdir_iff : ∀ e : Fin n × Fin n, e ∈ dirEdgesOf tris' ↔ (e.2, e.1) ∈ dirEdgesOf D.tris := by
    intro e
    simp only [dirEdgesOf, tris', Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, he⟩
      refine ⟨t, ht, ?_⟩
      dsimp [flipT] at he; rw [triDirEdges_mkTri] at he
      dsimp [triDirEdges]
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with h | h | h <;> simp [h]
    · rintro ⟨t, ht, he⟩
      refine ⟨flipT t, ⟨t, ht, rfl⟩, ?_⟩
      dsimp [flipT]; rw [triDirEdges_mkTri]
      dsimp [triDirEdges] at he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he ⊢
      rcases he with h | h | h
      · right; right; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
      · right; left; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
      · left; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
  have hhull_iff : ∀ e : Fin n × Fin n, e ∈ hullDirEdges tris' ↔ (e.2, e.1) ∈ hullDirEdges D.tris := by
    intro e
    simp only [hullDirEdges, Finset.mem_filter, hdir_iff]
  have hedges_eq : edgesOf tris' = edgesOf D.tris := by
    ext e
    simp only [edgesOf, tris', Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, he⟩
      refine ⟨t, ht, ?_⟩
      dsimp [flipT] at he; rw [triEdges_mkTri] at he
      dsimp [triEdges]
      simp only [Finset.mem_insert, Finset.mem_singleton] at he ⊢
      rcases he with rfl | rfl | rfl <;> simp [mkEdge_symm]
    · rintro ⟨t, ht, he⟩
      refine ⟨flipT t, ⟨t, ht, rfl⟩, ?_⟩
      dsimp [flipT]; rw [triEdges_mkTri]
      dsimp [triEdges] at he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he ⊢
      rcases he with rfl | rfl | rfl <;> simp [mkEdge_symm]
  have htriClosed_flip : ∀ t (x : ℝ × ℝ), x ∈ triClosed Q (flipT t) ↔ (x.1, -x.2) ∈ triClosed Q' t := by
    intro t x
    dsimp [flipT]; rw [triClosed_mkTri]
    simp only [Set.mem_ofPred_eq, triClosed, Q']
    have h1 : orient x (Q t.2.2) (Q t.2.1) = orient (x.1, -x.2) (Q' t.2.1) (Q' t.2.2) := by
      dsimp [Q', orient]; ring
    have h2 : orient (Q t.1) x (Q t.2.1) = orient (Q' t.1) (Q' t.2.1) (x.1, -x.2) := by
      dsimp [Q', orient]; ring
    have h3 : orient (Q t.1) (Q t.2.2) x = orient (Q' t.1) (x.1, -x.2) (Q' t.2.2) := by
      dsimp [Q', orient]; ring
    rw [h1, h2, h3]; dsimp [Q']; tauto
  have htriOpen_flip : ∀ t (x : ℝ × ℝ), x ∈ triOpen Q (flipT t) ↔ (x.1, -x.2) ∈ triOpen Q' t := by
    intro t x
    dsimp [flipT]; rw [triOpen_mkTri]
    simp only [Set.mem_ofPred_eq, triOpen, Q']
    have h1 : orient x (Q t.2.2) (Q t.2.1) = orient (x.1, -x.2) (Q' t.2.1) (Q' t.2.2) := by
      dsimp [Q', orient]; ring
    have h2 : orient (Q t.1) x (Q t.2.1) = orient (Q' t.1) (Q' t.2.1) (x.1, -x.2) := by
      dsimp [Q', orient]; ring
    have h3 : orient (Q t.1) (Q t.2.2) x = orient (Q' t.1) (x.1, -x.2) (Q' t.2.2) := by
      dsimp [Q', orient]; ring
    rw [h1, h2, h3]; dsimp [Q']; tauto
  refine ⟨tris', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨t₀, ht₀, rfl⟩ := Finset.mem_image.mp ht
    apply mkTri_canon
    have h := (D.canon t₀ ht₀).2.2
    have heq : orient (Q t₀.1) (Q t₀.2.2) (Q t₀.2.1) = orient (Q' t₀.1) (Q' t₀.2.1) (Q' t₀.2.2) := by
      dsimp [Q', orient]; ring
    linarith
  · intro x ⟨w, hw0, hw1, hx1, hx2⟩
    have hxc : inConv Q' (x.1, -x.2) := ⟨w, hw0, hw1, hx1, by
      dsimp [Q']; simp_rw [mul_neg, Finset.sum_neg_distrib, hx2]⟩
    obtain ⟨t₀, ht₀, hmem⟩ := D.cover (x.1, -x.2) hxc
    exact ⟨flipT t₀, Finset.mem_image_of_mem _ ht₀, (htriClosed_flip t₀ x).mpr hmem⟩
  · intro t₁ ht₁ t₂ ht₂ hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht₁
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ht₂
    have hab : a ≠ b := fun h => hne (congrArg flipT h)
    rw [Set.disjoint_left]
    intro x hx1 hx2
    exact Set.disjoint_left.mp (D.disjoint_open a ha b hb hab)
      ((htriOpen_flip a x).mp hx1) ((htriOpen_flip b x).mp hx2)
  · intro t ht v hv
    obtain ⟨t₀, ht₀, rfl⟩ := Finset.mem_image.mp ht
    have hmem : Q' v ∈ triClosed Q' t₀ := (htriClosed_flip t₀ (Q v)).mp hv
    have h1 := D.no_interior_pt t₀ ht₀ v hmem
    dsimp [flipT, mkTri]
    split_ifs <;> rcases h1 with rfl | rfl | rfl <;> simp
  · intro e t₁ ht₁ t₂ ht₂ he₁ he₂
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht₁
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ht₂
    congr 1
    have h1 : (e.2, e.1) ∈ triDirEdges a := by
      dsimp [flipT] at he₁; rw [triDirEdges_mkTri] at he₁; dsimp [triDirEdges]
      simp only [Finset.mem_insert, Finset.mem_singleton] at he₁ ⊢
      rcases he₁ with h | h | h
      · right; right; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
      · right; left; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
      · left; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
    have h2 : (e.2, e.1) ∈ triDirEdges b := by
      dsimp [flipT] at he₂; rw [triDirEdges_mkTri] at he₂; dsimp [triDirEdges]
      simp only [Finset.mem_insert, Finset.mem_singleton] at he₂ ⊢
      rcases he₂ with h | h | h
      · right; right; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
      · right; left; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
      · left; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
    exact D.edge_unique (e.2, e.1) a ha b hb h1 h2
  · rw [Finset.card_image_of_injOn (fun a ha b hb h => hflip_inj a ha b hb h), hedges_eq]
    exact D.euler
  · intro t₁ ht₁ t₂ ht₂
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht₁
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ht₂
    have hpath := D.dual_conn a ha b hb
    clear ha hb ht₁ ht₂
    induction hpath with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hadj ih =>
      obtain ⟨hx, hy, e, he1, he2⟩ := hadj
      refine Relation.ReflTransGen.tail ih
        ⟨Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ hy, (e.2, e.1), ?_, ?_⟩
      · dsimp [flipT]; rw [triDirEdges_mkTri]
        dsimp [triDirEdges] at he1; simp only [Finset.mem_insert, Finset.mem_singleton] at he1 ⊢
        rcases he1 with h | h | h
        · right; right; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
        · right; left; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
        · left; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
      · dsimp [flipT]; rw [triDirEdges_mkTri]
        dsimp [triDirEdges] at he2; simp only [Finset.mem_insert, Finset.mem_singleton] at he2 ⊢
        rcases he2 with h | h | h
        · right; right; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
        · right; left; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
        · left; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
  · intro e he w
    have h := D.hull_bd (e.2, e.1) ((hhull_iff e).mp he) w
    have heq : orient (Q e.1) (Q e.2) (Q w) = orient (Q' e.2) (Q' e.1) (Q' w) := by
      dsimp [Q', orient]; ring
    linarith
  · intro v
    have hcard : ((hullDirEdges tris').filter (fun e => e.1 = v)).card =
        ((hullDirEdges D.tris).filter (fun e => e.2 = v)).card := by
      refine Finset.card_bij (fun e _ => (e.2, e.1)) ?_ ?_ ?_
      · intro e he; simp only [Finset.mem_filter, hhull_iff] at he ⊢; exact ⟨he.1, he.2⟩
      · intro e₁ _ e₂ _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
      · intro e he; refine ⟨(e.2, e.1), ?_, rfl⟩
        simp only [Finset.mem_filter, hhull_iff] at he ⊢; exact ⟨he.1, he.2⟩
    rw [hcard]; exact D.hull_in v
  · intro v
    have hcard : ((hullDirEdges tris').filter (fun e => e.2 = v)).card =
        ((hullDirEdges D.tris).filter (fun e => e.1 = v)).card := by
      refine Finset.card_bij (fun e _ => (e.2, e.1)) ?_ ?_ ?_
      · intro e he; simp only [Finset.mem_filter, hhull_iff] at he ⊢; exact ⟨he.1, he.2⟩
      · intro e₁ _ e₂ _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
      · intro e he; refine ⟨(e.2, e.1), ?_, rfl⟩
        simp only [Finset.mem_filter, hhull_iff] at he ⊢; exact ⟨he.1, he.2⟩
    rw [hcard]; exact D.hull_out v
  · intro v
    have h1 : ((hullDirEdges tris').filter (fun e => e.1 = v)).card =
        ((hullDirEdges D.tris).filter (fun e => e.2 = v)).card := by
      refine Finset.card_bij (fun e _ => (e.2, e.1)) ?_ ?_ ?_
      · intro e he; simp only [Finset.mem_filter, hhull_iff] at he ⊢; exact ⟨he.1, he.2⟩
      · intro e₁ _ e₂ _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
      · intro e he; refine ⟨(e.2, e.1), ?_, rfl⟩
        simp only [Finset.mem_filter, hhull_iff] at he ⊢; exact ⟨he.1, he.2⟩
    have h2 : ((hullDirEdges tris').filter (fun e => e.2 = v)).card =
        ((hullDirEdges D.tris).filter (fun e => e.1 = v)).card := by
      refine Finset.card_bij (fun e _ => (e.2, e.1)) ?_ ?_ ?_
      · intro e he; simp only [Finset.mem_filter, hhull_iff] at he ⊢; exact ⟨he.1, he.2⟩
      · intro e₁ _ e₂ _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
      · intro e he; refine ⟨(e.2, e.1), ?_, rfl⟩
        simp only [Finset.mem_filter, hhull_iff] at he ⊢; exact ⟨he.1, he.2⟩
    rw [h1, h2, D.hull_bal v]

/-- Positive-orientation collinear fan base case. -/
lemma sweep_base_pos {k : ℕ} (hk : 2 ≤ k) (Q : Fin (k + 1) → ℝ × ℝ)
    (param : Fin k → ℝ) (hparam_mono : ∀ i j : Fin k, i < j → param i < param j)
    (hparam_eq : ∀ i : Fin k,
      (Q i.castSucc).1 - (Q ⟨0, by omega⟩).1 = param i * ((Q ⟨1, by omega⟩).1 - (Q ⟨0, by omega⟩).1) ∧
      (Q i.castSucc).2 - (Q ⟨0, by omega⟩).2 = param i * ((Q ⟨1, by omega⟩).2 - (Q ⟨0, by omega⟩).2))
    (hpos : 0 < orient (Q ⟨0, by omega⟩) (Q ⟨1, by omega⟩) (Q (Fin.last k))) :
    Nonempty (ValidTri Q) := by
  let p0 := Q ⟨0, by omega⟩
  let p1 := Q ⟨1, by omega⟩
  let q := Q (Fin.last k)
  have hor_line : ∀ (s1 s2 : ℝ) (z : ℝ × ℝ),
      orient (p0.1 + s1 * (p1.1 - p0.1), p0.2 + s1 * (p1.2 - p0.2))
             (p0.1 + s2 * (p1.1 - p0.1), p0.2 + s2 * (p1.2 - p0.2)) z =
      (s2 - s1) * orient p0 p1 z := by
    intro s1 s2 z; dsimp [orient]; ring
  have hQ_pt : ∀ i : Fin k,
      Q i.castSucc = (p0.1 + param i * (p1.1 - p0.1), p0.2 + param i * (p1.2 - p0.2)) := by
    intro i; ext <;> [linarith [(hparam_eq i).1]; linarith [(hparam_eq i).2]]
  have hor_pair : ∀ (i j : Fin k) (z : ℝ × ℝ),
      orient (Q i.castSucc) (Q j.castSucc) z = (param j - param i) * orient p0 p1 z := by
    intro i j z; rw [hQ_pt i, hQ_pt j, hor_line]
  let triAt : Fin (k - 1) → Fin (k + 1) × Fin (k + 1) × Fin (k + 1) := fun r =>
    mkTri ⟨r.val, by omega⟩ ⟨r.val + 1, by omega⟩ (Fin.last k)
  have htriAt_inj : Function.Injective triAt := by
    intro r₁ r₂ heq
    have h1 : mkEdge ⟨r₁.val, by omega⟩ ⟨r₁.val + 1, by omega⟩ ∈ triEdges (triAt r₁) := by
      dsimp [triAt]; rw [triEdges_mkTri]; simp
    rw [heq] at h1
    dsimp [triAt] at h1; rw [triEdges_mkTri] at h1
    simp only [Finset.mem_insert, Finset.mem_singleton, mkEdge_eq_iff, Fin.ext_iff, Fin.val_last] at h1
    ext; omega
  let tris := Finset.univ.image triAt
  have htris_card : tris.card = k - 1 := by
    rw [Finset.card_image_of_injective _ htriAt_inj, Finset.card_fin]
  have hedges_eq : edgesOf tris =
      (Finset.univ.image (fun r : Fin (k - 1) => mkEdge (⟨r.val, by omega⟩ : Fin (k + 1)) ⟨r.val + 1, by omega⟩)) ∪
      (Finset.univ.image (fun i : Fin k => mkEdge i.castSucc (Fin.last k))) := by
    ext e
    simp only [edgesOf, tris, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨_, ⟨r, rfl⟩, he⟩
      dsimp [triAt] at he; rw [triEdges_mkTri] at he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · left; exact ⟨r, rfl⟩
      · right; exact ⟨⟨r.val + 1, by omega⟩, rfl⟩
      · right; exact ⟨⟨r.val, by omega⟩, mkEdge_symm _ _⟩
    · rintro (⟨r, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨triAt r, ⟨r, rfl⟩, by dsimp [triAt]; rw [triEdges_mkTri]; simp⟩
      · by_cases hi : i.val < k - 1
        · refine ⟨triAt ⟨i.val, hi⟩, ⟨⟨i.val, hi⟩, rfl⟩, ?_⟩
          dsimp [triAt]; rw [triEdges_mkTri, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
          right; right; rw [mkEdge_symm]; rfl
        · refine ⟨triAt ⟨k - 2, by omega⟩, ⟨⟨k - 2, by omega⟩, rfl⟩, ?_⟩
          dsimp [triAt]; rw [triEdges_mkTri]
          have hsub : (⟨k - 2 + 1, by omega⟩ : Fin (k + 1)) = i.castSucc := by ext; simp; omega
          rw [hsub]; simp
  have hedges_card : (edgesOf tris).card = 2 * k - 1 := by
    rw [hedges_eq, Finset.card_union_of_disjoint]
    · rw [Finset.card_image_of_injective, Finset.card_image_of_injective, Finset.card_fin, Finset.card_fin]
      · omega
      · intro i j hij; rw [mkEdge_eq_iff] at hij; simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_last] at hij; ext; omega
      · intro r₁ r₂ hr; rw [mkEdge_eq_iff] at hr; simp only [Fin.ext_iff] at hr; ext; omega
    · rw [Finset.disjoint_left]
      intro e h1 h2
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h2
      rw [mkEdge_eq_iff] at hi; simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_last] at hi; omega
  have hhull_eq : ∀ e : Fin (k + 1) × Fin (k + 1), e ∈ hullDirEdges tris ↔
      (∃ r : Fin (k - 1), e = (⟨r.val, by omega⟩, ⟨r.val + 1, by omega⟩)) ∨
      e = (⟨k - 1, by omega⟩, Fin.last k) ∨ e = (Fin.last k, ⟨0, by omega⟩) := by
    intro e
    have hmem_dir : ∀ x : Fin (k + 1) × Fin (k + 1), x ∈ dirEdgesOf tris ↔
        ∃ r : Fin (k - 1), x = (⟨r.val, by omega⟩, ⟨r.val + 1, by omega⟩) ∨
          x = (⟨r.val + 1, by omega⟩, Fin.last k) ∨ x = (Fin.last k, ⟨r.val, by omega⟩) := by
      intro x
      simp only [dirEdgesOf, tris, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨r, rfl⟩, hx⟩; dsimp [triAt] at hx; rw [triDirEdges_mkTri] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx; exact ⟨r, hx⟩
      · rintro ⟨r, hx⟩; refine ⟨triAt r, ⟨r, rfl⟩, ?_⟩; dsimp [triAt]; rw [triDirEdges_mkTri]
        simp only [Finset.mem_insert, Finset.mem_singleton]; exact hx
    simp only [hullDirEdges, Finset.mem_filter, hmem_dir]
    constructor
    · rintro ⟨⟨r, he | he | he⟩, hnot⟩
      · left; exact ⟨r, he⟩
      · by_cases hr : r.val + 1 = k - 1
        · right; left; rw [he]; ext <;> simp [hr]
        · exfalso; apply hnot; refine ⟨⟨r.val + 1, by omega⟩, Or.inr (Or.inr ?_)⟩; rw [he]
      · by_cases hr : r.val = 0
        · right; right; rw [he]; exact Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp [hr]))
        · exfalso; apply hnot; refine ⟨⟨r.val - 1, by omega⟩, Or.inr (Or.inl ?_)⟩; rw [he]
          exact Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp))
    · rintro (⟨r, rfl⟩ | rfl | rfl)
      · refine ⟨⟨r, Or.inl rfl⟩, ?_⟩
        rintro ⟨r', h | h | h⟩ <;> (try have := r'.isLt) <;> (try have := r.isLt) <;> simp [Prod.mk.injEq, Fin.ext_iff, Fin.val_last] at h <;> try omega
      · refine ⟨⟨⟨k - 2, by omega⟩, Or.inr (Or.inl (by ext <;> simp; omega))⟩, ?_⟩
        rintro ⟨r', h | h | h⟩ <;> (try have := r'.isLt) <;> simp [Prod.mk.injEq, Fin.ext_iff, Fin.val_last] at h <;> try omega
      · refine ⟨⟨⟨0, by omega⟩, Or.inr (Or.inr rfl)⟩, ?_⟩
        rintro ⟨r', h | h | h⟩ <;> (try have := r'.isLt) <;> simp [Prod.mk.injEq, Fin.ext_iff, Fin.val_last] at h <;> try omega
  refine ⟨tris, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- canon
    intro t ht; obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp ht
    apply mkTri_canon
    have hpm := hparam_mono ⟨r.val, by omega⟩ ⟨r.val + 1, by omega⟩ (by simp)
    have hor := hor_pair ⟨r.val, by omega⟩ ⟨r.val + 1, by omega⟩ q
    exact (mul_pos (sub_pos.mpr hpm) hpos).trans_eq hor.symm
  · -- cover
    intro x ⟨w, hw0, hw1, hx1, hx2⟩
    let wq := w (Fin.last k)
    have hwq0 : 0 ≤ wq := hw0 (Fin.last k)
    have hsum_k : ∑ i : Fin k, w i.castSucc = 1 - wq := by
      have := Fin.sum_univ_castSucc w; linarith
    have hwq1 : wq ≤ 1 := by
      have : 0 ≤ ∑ i : Fin k, w i.castSucc := Finset.sum_nonneg fun i _ => hw0 i.castSucc
      linarith
    by_cases h1 : wq = 1
    · refine ⟨triAt ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
      have hothers : ∀ i : Fin k, w i.castSucc = 0 := fun i => by
        have := Finset.single_le_sum (fun j _ => hw0 j.castSucc) (Finset.mem_univ i)
        linarith [hw0 i.castSucc, hsum_k, h1]
      have h1' : w (Fin.last k) = 1 := h1
      have hx_eq : x = q := Prod.ext
        (by rw [← hx1, Fin.sum_univ_castSucc]; simp [hothers, q, h1'])
        (by rw [← hx2, Fin.sum_univ_castSucc]; simp [hothers, q, h1'])
      rw [hx_eq]; dsimp [triAt]; rw [triClosed_mkTri]
      refine ⟨by rw [orient_self_outer], by rw [orient_self_right], ?_⟩
      have hpm := hparam_mono ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)
      have hor := hor_pair ⟨0, by omega⟩ ⟨1, by omega⟩ q
      exact (mul_pos (sub_pos.mpr hpm) hpos).le.trans_eq hor.symm
    · have hden : 0 < 1 - wq := lt_of_le_of_ne (by linarith) (by intro h; exact h1 (by linarith))
      let s : ℝ := (∑ i : Fin k, w i.castSucc * param i) / (1 - wq)
      have hs_lo : param ⟨0, by omega⟩ ≤ s := by
        dsimp [s]; rw [le_div_iff₀ hden, mul_comm, ← hsum_k, Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw0 i.castSucc)
        by_cases hi0 : i = ⟨0, by omega⟩
        · rw [hi0]
        · exact (hparam_mono ⟨0, by omega⟩ i (Fin.lt_def.mpr (Nat.pos_of_ne_zero (fun h => hi0 (Fin.ext h))))).le
      have hs_hi : s ≤ param ⟨k - 1, by omega⟩ := by
        dsimp [s]; rw [div_le_iff₀ hden, mul_comm, ← hsum_k, Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw0 i.castSucc)
        by_cases hik : i = ⟨k - 1, by omega⟩
        · rw [hik]
        · exact (hparam_mono i ⟨k - 1, by omega⟩ (Fin.lt_def.mpr (by
            simp; have hi := i.isLt; have hne : i.val ≠ k - 1 := fun h => hik (Fin.ext h); omega))).le
      have hr_ex : ∃ r : Fin (k - 1), param ⟨r.val, by omega⟩ ≤ s ∧ s ≤ param ⟨r.val + 1, by omega⟩ := by
        let S := Finset.univ.filter (fun i : Fin k => param i ≤ s)
        have hSne : S.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs_lo⟩⟩
        obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image S (fun i : Fin k => i.val) hSne
        have hm_le : param m ≤ s := (Finset.mem_filter.mp hm).2
        by_cases hmk : m.val < k - 1
        · refine ⟨⟨m.val, hmk⟩, hm_le, ?_⟩
          by_contra hgt; push Not at hgt
          have := hmax ⟨m.val + 1, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt.le⟩)
          simp at this
        · have hmeq : m = ⟨k - 1, by omega⟩ := Fin.ext (by simp; have := m.isLt; omega)
          have hseq : s = param ⟨k - 1, by omega⟩ := le_antisymm hs_hi (hmeq ▸ hm_le)
          refine ⟨⟨k - 2, by omega⟩, ?_, ?_⟩
          · rw [hseq]; exact (hparam_mono ⟨k - 2, by omega⟩ ⟨k - 1, by omega⟩ (Fin.lt_def.mpr (by simp; omega))).le
          · rw [hseq]; exact le_of_eq (congrArg param (Fin.ext (by simp; omega)))
      obtain ⟨r, hr_lo, hr_hi⟩ := hr_ex
      let y : ℝ × ℝ := (p0.1 + s * (p1.1 - p0.1), p0.2 + s * (p1.2 - p0.2))
      have hx_comb : x = ((1 - wq) * y.1 + wq * q.1, (1 - wq) * y.2 + wq * q.2) := by
        have hs' : (1 - wq) * s = ∑ i : Fin k, w i.castSucc * param i := mul_div_cancel₀ _ hden.ne'
        apply Prod.ext
        · rw [← hx1, Fin.sum_univ_castSucc]
          have : ∑ i : Fin k, w i.castSucc * (Q i.castSucc).1 = (1 - wq) * y.1 := by
            have hterm : ∀ i : Fin k, w i.castSucc * (Q i.castSucc).1 =
                w i.castSucc * p0.1 + (w i.castSucc * param i) * (p1.1 - p0.1) := fun i => by
              rw [hQ_pt i]; ring
            simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_k, ← hs']; dsimp [y]; ring
          linarith
        · rw [← hx2, Fin.sum_univ_castSucc]
          have : ∑ i : Fin k, w i.castSucc * (Q i.castSucc).2 = (1 - wq) * y.2 := by
            have hterm : ∀ i : Fin k, w i.castSucc * (Q i.castSucc).2 =
                w i.castSucc * p0.2 + (w i.castSucc * param i) * (p1.2 - p0.2) := fun i => by
              rw [hQ_pt i]; ring
            simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_k, ← hs']; dsimp [y]; ring
          linarith
      refine ⟨triAt r, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
      dsimp [triAt]; rw [triClosed_mkTri, hx_comb]
      let a : Fin k := ⟨r.val, by omega⟩
      let b : Fin k := ⟨r.val + 1, by omega⟩
      have hpm : param a < param b := hparam_mono a b (Fin.lt_def.mpr (by dsimp [a, b]; omega))
      refine ⟨?_, ?_, ?_⟩
      · change 0 ≤ orient ((1 - wq) * y.1 + wq * q.1, (1 - wq) * y.2 + wq * q.2) (Q b.castSucc) q
        rw [orient_cyc, orient_convex_right, orient_self_right, mul_zero, add_zero,
            ← orient_cyc, hQ_pt b]
        dsimp [y]; rw [hor_line]; exact mul_nonneg hden.le (mul_nonneg (sub_nonneg.mpr hr_hi) hpos.le)
      · change 0 ≤ orient (Q a.castSucc) ((1 - wq) * y.1 + wq * q.1, (1 - wq) * y.2 + wq * q.2) q
        rw [show orient (Q a.castSucc) ((1 - wq) * y.1 + wq * q.1, (1 - wq) * y.2 + wq * q.2) q =
            orient q (Q a.castSucc) ((1 - wq) * y.1 + wq * q.1, (1 - wq) * y.2 + wq * q.2) from (orient_cyc _ _ _).symm,
            orient_convex_right, orient_self_outer, mul_zero, add_zero, orient_cyc, hQ_pt a]
        dsimp [y]; rw [hor_line]; exact mul_nonneg hden.le (mul_nonneg (sub_nonneg.mpr hr_lo) hpos.le)
      · change 0 ≤ orient (Q a.castSucc) (Q b.castSucc) ((1 - wq) * y.1 + wq * q.1, (1 - wq) * y.2 + wq * q.2)
        rw [orient_convex_right, hor_pair a b y, hor_pair a b q]
        have hy0 : orient p0 p1 y = 0 := by dsimp [y, orient]; ring
        rw [hy0, mul_zero, mul_zero, zero_add]
        exact mul_nonneg hwq0 (mul_nonneg (sub_nonneg.mpr hpm.le) hpos.le)
  · -- disjoint_open
    have hdisj_lt : ∀ r₁ r₂ : Fin (k - 1), r₁ < r₂ → Disjoint (triOpen Q (triAt r₁)) (triOpen Q (triAt r₂)) := by
      intro r₁ r₂ hlt
      rw [Set.disjoint_left]
      intro x hx1 hx2
      let i0 : Fin k := ⟨r₁.val, by omega⟩
      let i1 : Fin k := ⟨r₁.val + 1, by omega⟩
      let i2 : Fin k := ⟨r₂.val, by omega⟩
      have hlt_val : r₁.val < r₂.val := hlt
      have hi12 : param i1 ≤ param i2 := by
        by_cases he : i1 = i2
        · rw [he]
        · have hne : r₁.val + 1 ≠ r₂.val := fun h => he (Fin.ext h)
          exact (hparam_mono i1 i2 (Fin.lt_def.mpr (by dsimp [i1, i2]; omega))).le
      have hpm01 : 0 < param i1 - param i0 := sub_pos.mpr (hparam_mono i0 i1 (Fin.lt_def.mpr (by dsimp [i0, i1]; omega)))
      dsimp [triAt] at hx1 hx2; rw [triOpen_mkTri] at hx1 hx2
      have h1a : 0 < orient x (Q i1.castSucc) q := hx1.1
      have h1b : 0 < orient (Q i0.castSucc) x q := hx1.2.1
      have h1c : 0 < orient (Q i0.castSucc) (Q i1.castSucc) x := hx1.2.2
      have h2b : 0 < orient (Q i2.castSucc) x q := hx2.2.1
      have hbary := orient_bary_sum (Q i0.castSucc) (Q i1.castSucc) q x
      have hlt_x : orient (Q i0.castSucc) (Q i1.castSucc) x < orient (Q i0.castSucc) (Q i1.castSucc) q := by linarith
      rw [hor_pair i0 i1 x, hor_pair i0 i1 q] at hlt_x
      have hx_lt_q : orient p0 p1 x < orient p0 p1 q := by nlinarith only [hlt_x, hpm01]
      have hsum_id : orient x (Q i1.castSucc) q + orient (Q i2.castSucc) x q =
          orient (Q i1.castSucc) (Q i2.castSucc) x - orient (Q i1.castSucc) (Q i2.castSucc) q := by
        dsimp [orient]; ring
      rw [hor_pair i1 i2 x, hor_pair i1 i2 q] at hsum_id
      nlinarith only [hsum_id, h1a, h2b, hi12, hx_lt_q]
    intro t₁ ht₁ t₂ ht₂ hne
    obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp ht₁
    obtain ⟨r₂, _, rfl⟩ := Finset.mem_image.mp ht₂
    rcases lt_trichotomy r₁ r₂ with h | h | h
    · exact hdisj_lt r₁ r₂ h
    · exact (hne (congrArg triAt h)).elim
    · exact (hdisj_lt r₂ r₁ h).symm
  · -- no_interior_pt
    intro t ht v hv
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp ht
    by_cases hvk : v = Fin.last k
    · dsimp [triAt, mkTri]; split_ifs <;> simp [hvk]
    · have hv_ne : v.val ≠ k := fun h => hvk (Fin.ext h)
      let i : Fin k := ⟨v.val, by have := v.isLt; omega⟩
      have hveq : v = i.castSucc := Fin.ext rfl
      rw [hveq] at hv ⊢
      let a : Fin k := ⟨r.val, by omega⟩
      let b : Fin k := ⟨r.val + 1, by omega⟩
      dsimp [triAt] at hv ⊢; rw [triClosed_mkTri] at hv
      have h1 : 0 ≤ (param b - param i) * orient p0 p1 q := by rw [← hor_pair i b q]; exact hv.1
      have h2 : 0 ≤ (param i - param a) * orient p0 p1 q := by rw [← hor_pair a i q]; exact hv.2.1
      have hle1 : param i ≤ param b := by nlinarith only [h1, hpos]
      have hle2 : param a ≤ param i := by nlinarith only [h2, hpos]
      have hle1' : i.val ≤ r.val + 1 := by
        by_contra hgt; push Not at hgt
        have := hparam_mono b i (Fin.lt_def.mpr (by dsimp [b]; omega)); linarith
      have hle2' : r.val ≤ i.val := by
        by_contra hgt; push Not at hgt
        have := hparam_mono i a (Fin.lt_def.mpr (by dsimp [a]; omega)); linarith
      have hab : i.castSucc = a.castSucc ∨ i.castSucc = b.castSucc := by
        rcases (show i.val = r.val ∨ i.val = r.val + 1 by omega) with h | h
        · left; exact Fin.ext h
        · right; exact Fin.ext h
      dsimp [mkTri]; split_ifs <;> rcases hab with h | h <;> simp [h, a, b]
  · -- edge_unique
    intro e t₁ ht₁ t₂ ht₂ he₁ he₂
    obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp ht₁
    obtain ⟨r₂, _, rfl⟩ := Finset.mem_image.mp ht₂
    congr 1; ext
    dsimp [triAt] at he₁ he₂; rw [triDirEdges_mkTri] at he₁ he₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
    have h1 := r₁.isLt; have h2 := r₂.isLt
    rcases he₁ with rfl | rfl | rfl <;> rcases he₂ with h | h | h <;>
      simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_last] at h <;> omega
  · -- euler
    rw [htris_card, hedges_card]; omega
  · -- dual_conn
    intro t₁ ht₁ t₂ ht₂
    obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp ht₁
    obtain ⟨r₂, _, rfl⟩ := Finset.mem_image.mp ht₂
    have hstep : ∀ (r : Fin (k - 1)) (hr : r.val + 1 < k - 1),
        dualAdj tris (triAt r) (triAt ⟨r.val + 1, hr⟩) ∧
        dualAdj tris (triAt ⟨r.val + 1, hr⟩) (triAt r) := by
      intro r hr
      have hm1 : triAt r ∈ tris := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have hm2 : triAt ⟨r.val + 1, hr⟩ ∈ tris := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      refine ⟨⟨hm1, hm2, (⟨r.val + 1, by omega⟩, Fin.last k),
          by dsimp [triAt]; rw [triDirEdges_mkTri]; simp,
          by dsimp [triAt]; rw [triDirEdges_mkTri]; simp⟩,
        ⟨hm2, hm1, (Fin.last k, ⟨r.val + 1, by omega⟩),
          by dsimp [triAt]; rw [triDirEdges_mkTri]; simp,
          by dsimp [triAt]; rw [triDirEdges_mkTri]; simp⟩⟩
    have hwalk : ∀ a b : ℕ, (ha : a < k - 1) → (hb : b < k - 1) →
        Relation.ReflTransGen (dualAdj tris) (triAt ⟨a, ha⟩) (triAt ⟨b, hb⟩) := by
      intro a b ha hb
      by_cases hab : a ≤ b
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
        clear hab
        induction d with
        | zero => exact Relation.ReflTransGen.refl
        | succ d ih => exact Relation.ReflTransGen.tail (ih (by omega)) (hstep ⟨a + d, by omega⟩ hb).1
      · push Not at hab
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab.le
        clear hab
        induction d with
        | zero => exact Relation.ReflTransGen.refl
        | succ d ih => exact Relation.ReflTransGen.head (hstep ⟨b + d, by omega⟩ ha).2 (ih (by omega))
    exact hwalk r₁.val r₂.val r₁.isLt r₂.isLt
  · -- hull_bd
    intro e he w
    rw [hhull_eq] at he
    by_cases hwk : w = Fin.last k
    · subst hwk
      rcases he with ⟨r, rfl⟩ | rfl | rfl
      · have hpm := hparam_mono ⟨r.val, by omega⟩ ⟨r.val + 1, by omega⟩ (Fin.lt_def.mpr (by simp))
        have hor := hor_pair ⟨r.val, by omega⟩ ⟨r.val + 1, by omega⟩ q
        exact (mul_pos (sub_pos.mpr hpm) hpos).le.trans_eq hor.symm
      · rw [orient_self_right]
      · rw [orient_self_outer]
    · have hw_ne : w.val ≠ k := fun h => hwk (Fin.ext h)
      let i : Fin k := ⟨w.val, by have := w.isLt; omega⟩
      have hweq : w = i.castSucc := Fin.ext rfl
      rw [hweq]
      rcases he with ⟨r, rfl⟩ | rfl | rfl
      · have hor := hor_pair ⟨r.val, by omega⟩ ⟨r.val + 1, by omega⟩ (Q i.castSucc)
        have h0 : orient p0 p1 (Q i.castSucc) = 0 := by rw [hQ_pt i]; dsimp [orient]; ring
        change 0 ≤ orient (Q (⟨r.val, by omega⟩ : Fin k).castSucc) (Q (⟨r.val + 1, by omega⟩ : Fin k).castSucc) (Q i.castSucc)
        rw [hor, h0, mul_zero]
      · change 0 ≤ orient (Q (⟨k - 1, by omega⟩ : Fin k).castSucc) q (Q i.castSucc)
        rw [show orient (Q (⟨k - 1, by omega⟩ : Fin k).castSucc) q (Q i.castSucc) =
            orient (Q i.castSucc) (Q (⟨k - 1, by omega⟩ : Fin k).castSucc) q from (orient_cyc _ _ _).symm,
            hor_pair]
        have hle : param i ≤ param ⟨k - 1, by omega⟩ := by
          by_cases hik : i = ⟨k - 1, by omega⟩
          · rw [hik]
          · have hne : i.val ≠ k - 1 := fun h => hik (Fin.ext h)
            exact (hparam_mono i ⟨k - 1, by omega⟩ (Fin.lt_def.mpr (by simp; have := i.isLt; omega))).le
        exact mul_nonneg (sub_nonneg.mpr hle) hpos.le
      · change 0 ≤ orient q (Q (⟨0, by omega⟩ : Fin k).castSucc) (Q i.castSucc)
        rw [orient_cyc, hor_pair]
        have hle : param ⟨0, by omega⟩ ≤ param i := by
          by_cases hi0 : i = ⟨0, by omega⟩
          · rw [hi0]
          · have hne : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
            exact (hparam_mono ⟨0, by omega⟩ i (Fin.lt_def.mpr (by simp; omega))).le
        exact mul_nonneg (sub_nonneg.mpr hle) hpos.le
  · -- hull_out
    intro v; rw [Finset.card_le_one]
    intro e₁ he₁ e₂ he₂
    simp only [Finset.mem_filter, hhull_eq] at he₁ he₂
    rcases he₁.1 with ⟨r₁, rfl⟩ | rfl | rfl <;> rcases he₂.1 with ⟨r₂, rfl⟩ | rfl | rfl <;>
      simp only [Fin.ext_iff, Fin.val_last] at he₁ he₂ <;> ext <;> simp <;>
      (try have := r₁.isLt) <;> (try have := r₂.isLt) <;> omega
  · -- hull_in
    intro v; rw [Finset.card_le_one]
    intro e₁ he₁ e₂ he₂
    simp only [Finset.mem_filter, hhull_eq] at he₁ he₂
    rcases he₁.1 with ⟨r₁, rfl⟩ | rfl | rfl <;> rcases he₂.1 with ⟨r₂, rfl⟩ | rfl | rfl <;>
      simp only [Fin.ext_iff, Fin.val_last] at he₁ he₂ <;> ext <;> simp <;>
      (try have := r₁.isLt) <;> (try have := r₂.isLt) <;> omega
  · -- hull_bal
    intro v
    have hvlt := v.isLt
    have hout1 : ((hullDirEdges tris).filter (fun e => e.1 = v)).card = 1 := by
      rw [Finset.card_eq_one]
      by_cases hvk : v = Fin.last k
      · refine ⟨(Fin.last k, ⟨0, by omega⟩), ?_⟩
        ext e; simp only [Finset.mem_filter, Finset.mem_singleton, hhull_eq, hvk]
        constructor
        · rintro ⟨⟨r, rfl⟩ | rfl | rfl, h1⟩ <;> simp only [Fin.ext_iff, Fin.val_last] at h1
          · have := r.isLt; omega
          · omega
          · rfl
        · rintro rfl; exact ⟨Or.inr (Or.inr rfl), rfl⟩
      · have hv_ne : v.val ≠ k := fun h => hvk (Fin.ext h)
        by_cases hvk1 : v.val = k - 1
        · refine ⟨(⟨k - 1, by omega⟩, Fin.last k), ?_⟩
          ext e; simp only [Finset.mem_filter, Finset.mem_singleton, hhull_eq]
          constructor
          · rintro ⟨⟨r, rfl⟩ | rfl | rfl, h1⟩ <;> simp only [Fin.ext_iff, Fin.val_last] at h1
            · have := r.isLt; omega
            · rfl
            · omega
          · rintro rfl; exact ⟨Or.inr (Or.inl rfl), Fin.ext (by simp [hvk1])⟩
        · refine ⟨(⟨v.val, by omega⟩, ⟨v.val + 1, by omega⟩), ?_⟩
          ext e; simp only [Finset.mem_filter, Finset.mem_singleton, hhull_eq]
          constructor
          · rintro ⟨⟨r, rfl⟩ | rfl | rfl, h1⟩ <;> simp only [Fin.ext_iff, Fin.val_last] at h1
            · ext <;> simp [h1]
            · omega
            · omega
          · rintro rfl; exact ⟨Or.inl ⟨⟨v.val, by omega⟩, rfl⟩, Fin.ext rfl⟩
    have hin1 : ((hullDirEdges tris).filter (fun e => e.2 = v)).card = 1 := by
      rw [Finset.card_eq_one]
      by_cases hvk : v = Fin.last k
      · refine ⟨(⟨k - 1, by omega⟩, Fin.last k), ?_⟩
        ext e; simp only [Finset.mem_filter, Finset.mem_singleton, hhull_eq, hvk]
        constructor
        · rintro ⟨⟨r, rfl⟩ | rfl | rfl, h1⟩ <;> simp only [Fin.ext_iff, Fin.val_last] at h1
          · have := r.isLt; omega
          · rfl
          · omega
        · rintro rfl; exact ⟨Or.inr (Or.inl rfl), rfl⟩
      · have hv_ne : v.val ≠ k := fun h => hvk (Fin.ext h)
        by_cases hv0 : v.val = 0
        · refine ⟨(Fin.last k, ⟨0, by omega⟩), ?_⟩
          ext e; simp only [Finset.mem_filter, Finset.mem_singleton, hhull_eq]
          constructor
          · rintro ⟨⟨r, rfl⟩ | rfl | rfl, h1⟩ <;> simp only [Fin.ext_iff, Fin.val_last] at h1
            · omega
            · omega
            · rfl
          · rintro rfl; exact ⟨Or.inr (Or.inr rfl), Fin.ext (by simp [hv0])⟩
        · refine ⟨(⟨v.val - 1, by omega⟩, ⟨v.val, by omega⟩), ?_⟩
          ext e; simp only [Finset.mem_filter, Finset.mem_singleton, hhull_eq]
          constructor
          · rintro ⟨⟨r, rfl⟩ | rfl | rfl, h1⟩ <;> simp only [Fin.ext_iff, Fin.val_last] at h1
            · ext <;> simp <;> omega
            · omega
            · omega
          · rintro rfl
            refine ⟨Or.inl ⟨⟨v.val - 1, by omega⟩, ?_⟩, Fin.ext rfl⟩
            exact Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp; omega))
    rw [hout1, hin1]

/-- Base case: Q 0 < ... < Q (k-1) collinear in lex order, Q k not on the line. -/
lemma sweep_base_validTri {k : ℕ} (hk : 2 ≤ k) (Q : Fin (k + 1) → ℝ × ℝ)
    (hlex : ∀ i j : Fin (k + 1), i < j → lexLt (Q i) (Q j))
    (hcol : ∀ i : Fin k, orient (Q ⟨0, by omega⟩) (Q ⟨1, by omega⟩) (Q i.castSucc) = 0)
    (hlast : orient (Q ⟨0, by omega⟩) (Q ⟨1, by omega⟩) (Q (Fin.last k)) ≠ 0) :
    Nonempty (ValidTri Q) := by
  let p0 := Q ⟨0, by omega⟩
  let p1 := Q ⟨1, by omega⟩
  have hlex01 : lexLt p0 p1 := hlex ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.lt_def.mpr (by norm_num))
  have h01_ne : p0 ≠ p1 := fun h => by rcases hlex01 with h1 | ⟨_, h2⟩ <;> rw [h] at * <;> linarith
  let param : Fin k → ℝ := fun i =>
    if p0.1 < p1.1 then ((Q i.castSucc).1 - p0.1) / (p1.1 - p0.1)
    else ((Q i.castSucc).2 - p0.2) / (p1.2 - p0.2)
  have hparam_eq : ∀ i : Fin k,
      (Q i.castSucc).1 - p0.1 = param i * (p1.1 - p0.1) ∧
      (Q i.castSucc).2 - p0.2 = param i * (p1.2 - p0.2) := by
    intro i
    obtain ⟨t, hx, hy⟩ := collinear_ratio h01_ne (hcol i)
    have hsx : (Q i.castSucc).1 - p0.1 = (t + 1) * (p1.1 - p0.1) := by linarith
    have hsy : (Q i.castSucc).2 - p0.2 = (t + 1) * (p1.2 - p0.2) := by linarith
    dsimp [param]
    split_ifs with hx'
    · have hd : p1.1 - p0.1 ≠ 0 := by linarith
      have hs : ((Q i.castSucc).1 - p0.1) / (p1.1 - p0.1) = t + 1 := by rw [hsx]; field_simp [hd]
      rw [hs]; exact ⟨hsx, hsy⟩
    · rcases hlex01 with h1 | ⟨_, hy'⟩
      · exact (hx' h1).elim
      · have hd : p1.2 - p0.2 ≠ 0 := by linarith
        have hs : ((Q i.castSucc).2 - p0.2) / (p1.2 - p0.2) = t + 1 := by rw [hsy]; field_simp [hd]
        rw [hs]; exact ⟨hsx, hsy⟩
  have hparam_mono : ∀ i j : Fin k, i < j → param i < param j := by
    intro i j hij
    have hlt := hlex i.castSucc j.castSucc (by simpa using hij)
    have hi := hparam_eq i; have hj := hparam_eq j
    rcases hlex01 with hx | ⟨hx, hy⟩
    · have h1 : (Q j.castSucc).1 - (Q i.castSucc).1 = (param j - param i) * (p1.1 - p0.1) := by
        linarith [hi.1, hj.1]
      rcases hlt with hlx | ⟨hlx, hly⟩
      · nlinarith only [h1, hlx, hx]
      · exfalso
        have hp : param j = param i := by nlinarith only [h1, hlx, hx]
        have h2 : (Q j.castSucc).2 - (Q i.castSucc).2 = (param j - param i) * (p1.2 - p0.2) := by
          linarith [hi.2, hj.2]
        rw [hp, sub_self, zero_mul] at h2; linarith
    · have hx0 : p1.1 - p0.1 = 0 := by linarith
      have h1 : (Q j.castSucc).1 - (Q i.castSucc).1 = 0 := by
        rw [hx0, mul_zero] at hi hj; linarith [hi.1, hj.1]
      have h2 : (Q j.castSucc).2 - (Q i.castSucc).2 = (param j - param i) * (p1.2 - p0.2) := by
        linarith [hi.2, hj.2]
      rcases hlt with hlx | ⟨_, hly⟩
      · linarith
      · nlinarith only [h2, hly, hy]
  rcases lt_or_gt_of_ne hlast with hneg | hpos
  · let Q' : Fin (k + 1) → ℝ × ℝ := fun i => ((Q i).1, -(Q i).2)
    have hpos' : 0 < orient (Q' ⟨0, by omega⟩) (Q' ⟨1, by omega⟩) (Q' (Fin.last k)) := by
      have : orient (Q' ⟨0, by omega⟩) (Q' ⟨1, by omega⟩) (Q' (Fin.last k)) =
          -orient (Q ⟨0, by omega⟩) (Q ⟨1, by omega⟩) (Q (Fin.last k)) := by dsimp [Q', orient]; ring
      linarith
    obtain ⟨D'⟩ := sweep_base_pos hk Q' param hparam_mono (fun i => by
      dsimp [Q']; exact ⟨(hparam_eq i).1, by change -(Q i.castSucc).2 - -(Q ⟨0, by omega⟩).2 = param i * (-(Q ⟨1, by omega⟩).2 - -(Q ⟨0, by omega⟩).2); linear_combination -(hparam_eq i).2⟩) hpos'
    exact ⟨D'.reflectY⟩
  · exact sweep_base_pos hk Q param hparam_mono hparam_eq hpos

lemma triClosed_iff_edges {n : ℕ} {Q : Fin n → ℝ × ℝ} {t : Fin n × Fin n × Fin n} {x : ℝ × ℝ} :
    x ∈ triClosed Q t ↔
      0 ≤ orient (Q t.1) (Q t.2.1) x ∧ 0 ≤ orient (Q t.2.1) (Q t.2.2) x ∧
      0 ≤ orient (Q t.2.2) (Q t.1) x := by
  dsimp [triClosed]
  rw [orient_cyc x (Q t.2.1) (Q t.2.2), ← orient_cyc (Q t.2.2) (Q t.1) x]
  tauto

lemma triOpen_iff_edges {n : ℕ} {Q : Fin n → ℝ × ℝ} {t : Fin n × Fin n × Fin n} {x : ℝ × ℝ} :
    x ∈ triOpen Q t ↔
      0 < orient (Q t.1) (Q t.2.1) x ∧ 0 < orient (Q t.2.1) (Q t.2.2) x ∧
      0 < orient (Q t.2.2) (Q t.1) x := by
  dsimp [triOpen]
  rw [orient_cyc x (Q t.2.1) (Q t.2.2), ← orient_cyc (Q t.2.2) (Q t.1) x]
  tauto

/-- Given X0 ∈ triOpen Q t0 and X1 ≠ Q v for all v, we can perturb X0 inside triOpen Q t0
    to X0' so that the line through X1 and X0' avoids all Q v (hence seg s ≠ Q v on [0,1]). -/
lemma exists_avoiding_pt {n : ℕ} {Q : Fin n → ℝ × ℝ} {t0 : Fin n × Fin n × Fin n}
    {X0 X1 : ℝ × ℝ} (hX0 : X0 ∈ triOpen Q t0) (hX01 : X0 ≠ X1)
    (hX1_ne : ∀ v : Fin n, Q v ≠ X1)
    {P : ℝ × ℝ → Prop} (hP_open : ∃ r > 0, ∀ y : ℝ × ℝ,
      |y.1 - X0.1| < r → |y.2 - X0.2| < r → P y) :
    ∃ X0' : ℝ × ℝ, X0' ∈ triOpen Q t0 ∧ P X0' ∧
      ∀ v : Fin n, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        (X0'.1 + s * (X1.1 - X0'.1), X0'.2 + s * (X1.2 - X0'.2)) ≠ Q v := by
  obtain ⟨rP, hrP, hP⟩ := hP_open
  rw [triOpen_iff_edges] at hX0
  let u : ℝ × ℝ := (-(X1.2 - X0.2), X1.1 - X0.1)
  have hu_pos : 0 < u.1 ^ 2 + u.2 ^ 2 := by
    have : (X1.1 - X0.1) ^ 2 + (X1.2 - X0.2) ^ 2 > 0 := by
      by_contra h; push Not at h
      have h1 : X1.1 - X0.1 = 0 := by nlinarith [sq_nonneg (X1.1 - X0.1), sq_nonneg (X1.2 - X0.2)]
      have h2 : X1.2 - X0.2 = 0 := by nlinarith [sq_nonneg (X1.1 - X0.1), sq_nonneg (X1.2 - X0.2)]
      exact hX01 (Prod.ext (by linarith) (by linarith))
    dsimp [u]; linarith
  let pt : ℝ → ℝ × ℝ := fun τ => (X0.1 + τ * u.1, X0.2 + τ * u.2)
  have hcont_or : ∀ a b : ℝ × ℝ, Continuous (fun τ => orient a b (pt τ)) := fun a b => by
    dsimp [orient, pt]; fun_prop
  have hopen1 : ∀ᶠ τ in nhds (0 : ℝ), 0 < orient (Q t0.1) (Q t0.2.1) (pt τ) :=
    (hcont_or _ _).continuousAt.eventually (by simpa [pt] using lt_mem_nhds hX0.1)
  have hopen2 : ∀ᶠ τ in nhds (0 : ℝ), 0 < orient (Q t0.2.1) (Q t0.2.2) (pt τ) :=
    (hcont_or _ _).continuousAt.eventually (by simpa [pt] using lt_mem_nhds hX0.2.1)
  have hopen3 : ∀ᶠ τ in nhds (0 : ℝ), 0 < orient (Q t0.2.2) (Q t0.1) (pt τ) :=
    (hcont_or _ _).continuousAt.eventually (by simpa [pt] using lt_mem_nhds hX0.2.2)
  have hopenP : ∀ᶠ τ in nhds (0 : ℝ), |τ * u.1| < rP ∧ |τ * u.2| < rP := by
    have hc1 : Continuous (fun τ : ℝ => |τ * u.1|) := (continuous_id.mul continuous_const).abs
    have hc2 : Continuous (fun τ : ℝ => |τ * u.2|) := (continuous_id.mul continuous_const).abs
    have h1 : ∀ᶠ τ in nhds (0 : ℝ), |τ * u.1| < rP :=
      (hc1.continuousAt (x := (0 : ℝ))).eventually (by simpa using gt_mem_nhds hrP)
    have h2 : ∀ᶠ τ in nhds (0 : ℝ), |τ * u.2| < rP :=
      (hc2.continuousAt (x := (0 : ℝ))).eventually (by simpa using gt_mem_nhds hrP)
    exact h1.and h2
  have hall := hopen1.and (hopen2.and (hopen3.and hopenP))
  rw [Metric.eventually_nhds_iff] at hall
  obtain ⟨r, hr_pos, hr⟩ := hall
  have hbad_fin : (⋃ v : Fin n, {τ : ℝ | orient X1 (Q v) (pt τ) = 0}).Finite := by
    refine Set.finite_iUnion fun v => ?_
    refine Set.Subsingleton.finite ?_
    intro τ₁ hτ₁ τ₂ hτ₂
    simp only [Set.mem_ofPred_eq] at hτ₁ hτ₂
    have hsub : (τ₁ - τ₂) * (((Q v).1 - X1.1) * u.2 - ((Q v).2 - X1.2) * u.1) = 0 := by
      dsimp [orient, pt] at hτ₁ hτ₂; linear_combination hτ₁ - hτ₂
    by_contra hne
    have hcoeff : ((Q v).1 - X1.1) * u.2 - ((Q v).2 - X1.2) * u.1 = 0 :=
      (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
    have hconst : orient X1 (Q v) X0 = 0 := by
      dsimp [orient, pt] at hτ₁ ⊢; linear_combination hτ₁ - τ₁ * hcoeff
    have hsq_id : (((Q v).1 - X1.1) ^ 2 + ((Q v).2 - X1.2) ^ 2) * (u.1 ^ 2 + u.2 ^ 2) =
        (orient X1 (Q v) X0) ^ 2 + (((Q v).1 - X1.1) * u.2 - ((Q v).2 - X1.2) * u.1) ^ 2 := by
      dsimp [orient, u]; ring
    rw [hconst, hcoeff] at hsq_id
    have hsq : (((Q v).1 - X1.1) ^ 2 + ((Q v).2 - X1.2) ^ 2) * (u.1 ^ 2 + u.2 ^ 2) = 0 := by
      linarith
    have hv0 : ((Q v).1 - X1.1) ^ 2 + ((Q v).2 - X1.2) ^ 2 = 0 :=
      (mul_eq_zero.mp hsq).resolve_right hu_pos.ne'
    have h1 : (Q v).1 - X1.1 = 0 := by nlinarith [sq_nonneg ((Q v).1 - X1.1), sq_nonneg ((Q v).2 - X1.2)]
    have h2 : (Q v).2 - X1.2 = 0 := by nlinarith [sq_nonneg ((Q v).1 - X1.1), sq_nonneg ((Q v).2 - X1.2)]
    exact hX1_ne v (Prod.ext (by linarith) (by linarith))
  have hdiff : (Set.Ioo (0 : ℝ) r \ ⋃ v : Fin n, {τ : ℝ | orient X1 (Q v) (pt τ) = 0}).Nonempty :=
    ((Set.Ioo_infinite hr_pos).sdiff hbad_fin).nonempty
  obtain ⟨τ, ⟨hτ0, hτr⟩, hτ_good⟩ := hdiff
  have hdist : dist τ 0 < r := by rw [Real.dist_eq, sub_zero, abs_of_pos hτ0]; exact hτr
  obtain ⟨ho1, ho2, ho3, hp1, hp2⟩ := hr hdist
  refine ⟨pt τ, triOpen_iff_edges.mpr ⟨ho1, ho2, ho3⟩,
    hP (pt τ) (by simpa [pt] using hp1) (by simpa [pt] using hp2), ?_⟩
  intro v s hs0 hs1 heq
  have hor_ne : orient X1 (Q v) (pt τ) ≠ 0 := by
    intro h0; exact hτ_good (Set.mem_iUnion.mpr ⟨v, h0⟩)
  have hor_seg : orient X1 (Q v) ((pt τ).1 + s * (X1.1 - (pt τ).1),
      (pt τ).2 + s * (X1.2 - (pt τ).2)) = (1 - s) * orient X1 (Q v) (pt τ) := by
    dsimp [orient]; ring
  rw [heq, orient_self_right] at hor_seg
  have hs_eq : s = 1 := by
    have := (mul_eq_zero.mp hor_seg.symm).resolve_right hor_ne
    linarith
  subst hs_eq
  have hX1eq : Q v = X1 := by
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    exact Prod.ext (by linarith) (by linarith)
  exact hX1_ne v hX1eq

/-- Ray exit lemma for any subset S ⊆ D.tris: a segment from inside S to outside S
    that avoids all vertices exits S through the open interior of a boundary edge of S. -/
lemma ray_exits_tri_set {n : ℕ} {Q : Fin n → ℝ × ℝ} (D : ValidTri Q)
    (S : Finset (Fin n × Fin n × Fin n)) (hS : S ⊆ D.tris)
    {X0 X1 : ℝ × ℝ}
    (hX0 : ∃ t0 ∈ S, X0 ∈ triClosed Q t0)
    (hX1 : ∀ t ∈ S, X1 ∉ triClosed Q t)
    (havoid : ∀ v : Fin n, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      (X0.1 + s * (X1.1 - X0.1), X0.2 + s * (X1.2 - X0.2)) ≠ Q v) :
    ∃ (t : Fin n × Fin n × Fin n) (u v : Fin n) (s lam : ℝ),
      t ∈ S ∧ (u, v) ∈ triDirEdges t ∧ (v, u) ∉ dirEdgesOf S ∧
      0 ≤ s ∧ s < 1 ∧ 0 < lam ∧ lam < 1 ∧
      (X0.1 + s * (X1.1 - X0.1), X0.2 + s * (X1.2 - X0.2)) =
        ((1 - lam) * (Q u).1 + lam * (Q v).1, (1 - lam) * (Q u).2 + lam * (Q v).2) ∧
      orient (Q u) (Q v) X1 < 0 := by
  let seg : ℝ → ℝ × ℝ := fun s => (X0.1 + s * (X1.1 - X0.1), X0.2 + s * (X1.2 - X0.2))
  have hcont_or : ∀ a b : ℝ × ℝ, Continuous (fun s => orient a b (seg s)) := fun a b => by
    dsimp [orient, seg]; fun_prop
  have hclosed_tri : ∀ t : Fin n × Fin n × Fin n, IsClosed {s : ℝ | seg s ∈ triClosed Q t} := fun t => by
    have heq : {s : ℝ | seg s ∈ triClosed Q t} =
        {s : ℝ | 0 ≤ orient (Q t.1) (Q t.2.1) (seg s)} ∩
        ({s : ℝ | 0 ≤ orient (Q t.2.1) (Q t.2.2) (seg s)} ∩
         {s : ℝ | 0 ≤ orient (Q t.2.2) (Q t.1) (seg s)}) := by
      ext s; exact triClosed_iff_edges
    rw [heq]
    exact (isClosed_le continuous_const (hcont_or _ _)).inter
      ((isClosed_le continuous_const (hcont_or _ _)).inter
       (isClosed_le continuous_const (hcont_or _ _)))
  let A : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ ⋃ t ∈ S, {s : ℝ | seg s ∈ triClosed Q t}
  have hA_closed : IsClosed A :=
    isClosed_Icc.inter (S.finite_toSet.isClosed_biUnion fun t _ => hclosed_tri t)
  have hA_ne : A.Nonempty := by
    obtain ⟨t0, ht0, hX0t⟩ := hX0
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, Set.mem_biUnion ht0 ?_⟩
    show seg 0 ∈ triClosed Q t0
    have : seg 0 = X0 := Prod.ext (by simp [seg]) (by simp [seg])
    rwa [this]
  have hA_bdd : BddAbove A := ⟨1, fun _ hs => hs.1.2⟩
  let sstar : ℝ := sSup A
  have hsstar_mem : sstar ∈ A := hA_closed.csSup_mem hA_ne hA_bdd
  have hs0 : 0 ≤ sstar := hsstar_mem.1.1
  have hs1_le : sstar ≤ 1 := hsstar_mem.1.2
  have hs1 : sstar < 1 := by
    apply hs1_le.lt_of_ne
    intro h
    obtain ⟨t, ht, hmem⟩ := Set.mem_iUnion₂.mp hsstar_mem.2
    have : seg sstar = X1 := Prod.ext (by dsimp [seg]; rw [h]; ring) (by dsimp [seg]; rw [h]; ring)
    exact hX1 t ht (this ▸ hmem)
  have hnot_gt : ∀ s : ℝ, sstar < s → s ≤ 1 → ∀ t ∈ S, seg s ∉ triClosed Q t := by
    intro s hgt hsle t ht hmem
    have hmemA : s ∈ A := ⟨⟨by linarith, hsle⟩, Set.mem_biUnion ht hmem⟩
    linarith [le_csSup hA_bdd hmemA]
  obtain ⟨t, htS, ht_mem⟩ := Set.mem_iUnion₂.mp hsstar_mem.2
  have ht_edges := triClosed_iff_edges.mp ht_mem
  have hcan := D.canon t (hS htS)
  have hpos_t : 0 < orient (Q t.1) (Q t.2.1) (Q t.2.2) := hcan.2.2
  have hnot_open : ¬ seg sstar ∈ triOpen Q t := by
    intro hopen
    rw [triOpen_iff_edges] at hopen
    have hev : ∀ᶠ s in nhds sstar, seg s ∈ triOpen Q t := by
      have h1 := (hcont_or (Q t.1) (Q t.2.1)).continuousAt.eventually (lt_mem_nhds hopen.1)
      have h2 := (hcont_or (Q t.2.1) (Q t.2.2)).continuousAt.eventually (lt_mem_nhds hopen.2.1)
      have h3 := (hcont_or (Q t.2.2) (Q t.1)).continuousAt.eventually (lt_mem_nhds hopen.2.2)
      exact (h1.and (h2.and h3)).mono fun s ⟨a, b, c⟩ => triOpen_iff_edges.mpr ⟨a, b, c⟩
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨ε, hε, hball⟩ := hev
    let s' := min 1 (sstar + ε / 2)
    have hs'_gt : sstar < s' := lt_min hs1 (by linarith)
    have hs'_le : s' ≤ 1 := min_le_left _ _
    have hdist : dist s' sstar < ε := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs'_gt)]
      have : s' ≤ sstar + ε / 2 := min_le_right _ _
      linarith
    have ho := triOpen_iff_edges.mp (hball hdist)
    exact hnot_gt s' hs'_gt hs'_le t htS (triClosed_iff_edges.mpr ⟨ho.1.le, ho.2.1.le, ho.2.2.le⟩)
  have h_edge_case : ∀ (u v w : Fin n),
      (u, v) ∈ triDirEdges t →
      0 < orient (Q u) (Q v) (Q w) →
      orient (Q u) (Q v) (seg sstar) = 0 →
      0 ≤ orient (Q v) (Q w) (seg sstar) →
      0 ≤ orient (Q w) (Q u) (seg sstar) →
      (∀ x : ℝ × ℝ, x ∈ triClosed Q t ↔
        0 ≤ orient (Q u) (Q v) x ∧ 0 ≤ orient (Q v) (Q w) x ∧ 0 ≤ orient (Q w) (Q u) x) →
      ∃ (u' v' : Fin n) (lam : ℝ),
        (u', v') ∈ triDirEdges t ∧ (v', u') ∉ dirEdgesOf S ∧
        0 < lam ∧ lam < 1 ∧
        seg sstar = ((1 - lam) * (Q u').1 + lam * (Q v').1,
                     (1 - lam) * (Q u').2 + lam * (Q v').2) ∧
        orient (Q u') (Q v') X1 < 0 := by
    intro u v w huv hpos_uvw h0 hvw hwu htri_iff
    have hsum : orient (Q v) (Q w) (seg sstar) + orient (Q w) (Q u) (seg sstar) +
        orient (Q u) (Q v) (seg sstar) = orient (Q u) (Q v) (Q w) := by
      dsimp [orient]; ring
    have hcram : orient (Q u) (Q v) (Q w) * (seg sstar).1 =
          orient (Q v) (Q w) (seg sstar) * (Q u).1 + orient (Q w) (Q u) (seg sstar) * (Q v).1 +
          orient (Q u) (Q v) (seg sstar) * (Q w).1 ∧
        orient (Q u) (Q v) (Q w) * (seg sstar).2 =
          orient (Q v) (Q w) (seg sstar) * (Q u).2 + orient (Q w) (Q u) (seg sstar) * (Q v).2 +
          orient (Q u) (Q v) (seg sstar) * (Q w).2 := by
      dsimp [orient]; constructor <;> ring
    have hvw_pos : 0 < orient (Q v) (Q w) (seg sstar) := by
      apply hvw.lt_of_ne
      intro hvw0
      have hwu_eq : orient (Q w) (Q u) (seg sstar) = orient (Q u) (Q v) (Q w) := by linarith
      have h1 : (seg sstar).1 = (Q v).1 := by
        have := hcram.1; rw [h0, ← hvw0, hwu_eq] at this; nlinarith only [this, hpos_uvw]
      have h2 : (seg sstar).2 = (Q v).2 := by
        have := hcram.2; rw [h0, ← hvw0, hwu_eq] at this; nlinarith only [this, hpos_uvw]
      exact havoid v sstar hs0 hs1_le (Prod.ext h1 h2)
    have hwu_pos : 0 < orient (Q w) (Q u) (seg sstar) := by
      apply hwu.lt_of_ne
      intro hwu0
      have hvw_eq : orient (Q v) (Q w) (seg sstar) = orient (Q u) (Q v) (Q w) := by linarith
      have h1 : (seg sstar).1 = (Q u).1 := by
        have := hcram.1; rw [h0, ← hwu0, hvw_eq] at this; nlinarith only [this, hpos_uvw]
      have h2 : (seg sstar).2 = (Q u).2 := by
        have := hcram.2; rw [h0, ← hwu0, hvw_eq] at this; nlinarith only [this, hpos_uvw]
      exact havoid u sstar hs0 hs1_le (Prod.ext h1 h2)
    let lam : ℝ := orient (Q w) (Q u) (seg sstar) / orient (Q u) (Q v) (Q w)
    have hlam0 : 0 < lam := div_pos hwu_pos hpos_uvw
    have hlam1 : lam < 1 := by
      dsimp [lam]; rw [div_lt_one hpos_uvw]; linarith
    have h1sub : 1 - lam = orient (Q v) (Q w) (seg sstar) / orient (Q u) (Q v) (Q w) := by
      dsimp [lam]; rw [one_sub_div hpos_uvw.ne']; congr 1; linarith
    have hseg_eq : seg sstar =
        ((1 - lam) * (Q u).1 + lam * (Q v).1, (1 - lam) * (Q u).2 + lam * (Q v).2) := by
      have hc1 := hcram.1; have hc2 := hcram.2
      rw [h0, zero_mul, add_zero] at hc1 hc2
      rw [h1sub]; dsimp [lam]
      apply Prod.ext
      · field_simp [hpos_uvw.ne']; linarith
      · field_simp [hpos_uvw.ne']; linarith
    have hX1_neg : orient (Q u) (Q v) X1 < 0 := by
      have hev1 := (hcont_or (Q v) (Q w)).continuousAt.eventually (lt_mem_nhds hvw_pos)
      have hev2 := (hcont_or (Q w) (Q u)).continuousAt.eventually (lt_mem_nhds hwu_pos)
      have hev := hev1.and hev2
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨ε, hε, hball⟩ := hev
      let s' := min 1 (sstar + ε / 2)
      have hs'_gt : sstar < s' := lt_min hs1 (by linarith)
      have hs'_le : s' ≤ 1 := min_le_left _ _
      have hdist : dist s' sstar < ε := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs'_gt)]
        have : s' ≤ sstar + ε / 2 := min_le_right _ _
        linarith
      obtain ⟨hv', hw'⟩ := hball hdist
      have hneg_s' : orient (Q u) (Q v) (seg s') < 0 := by
        by_contra hge; push Not at hge
        exact hnot_gt s' hs'_gt hs'_le t htS ((htri_iff _).mpr ⟨hge, hv'.le, hw'.le⟩)
      have haff : (1 - sstar) * orient (Q u) (Q v) (seg s') =
          (s' - sstar) * orient (Q u) (Q v) X1 := by
        have hseg' : orient (Q u) (Q v) (seg s') =
            (1 - s') * orient (Q u) (Q v) X0 + s' * orient (Q u) (Q v) X1 := by
          dsimp [orient, seg]; ring
        have hsegs : orient (Q u) (Q v) (seg sstar) =
            (1 - sstar) * orient (Q u) (Q v) X0 + sstar * orient (Q u) (Q v) X1 := by
          dsimp [orient, seg]; ring
        rw [h0] at hsegs
        linear_combination (1 - sstar) * hseg' - (1 - s') * hsegs
      have h1s : 0 < 1 - sstar := by linarith
      have hds : 0 < s' - sstar := by linarith
      nlinarith only [haff, h1s, hds, hneg_s']
    have hnot_opp : (v, u) ∉ dirEdgesOf S := by
      intro hmem_opp
      obtain ⟨t₂, ht₂S, hvu_mem⟩ := Finset.mem_biUnion.mp hmem_opp
      have hcan₂ := D.canon t₂ (hS ht₂S)
      have hw₂_ex : ∃ w₂ : Fin n, 0 < orient (Q v) (Q u) (Q w₂) ∧
          ∀ x : ℝ × ℝ, x ∈ triClosed Q t₂ ↔
            0 ≤ orient (Q v) (Q u) x ∧ 0 ≤ orient (Q u) (Q w₂) x ∧ 0 ≤ orient (Q w₂) (Q v) x := by
        dsimp [triDirEdges] at hvu_mem
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hvu_mem
        rcases hvu_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨t₂.2.2, hcan₂.2.2, fun x => triClosed_iff_edges⟩
        · exact ⟨t₂.1, by rw [← orient_cyc]; exact hcan₂.2.2, fun x => by
            rw [triClosed_iff_edges]; tauto⟩
        · exact ⟨t₂.2.1, by rw [orient_cyc]; exact hcan₂.2.2, fun x => by
            rw [triClosed_iff_edges]; tauto⟩
      obtain ⟨w₂, hpos₂, ht₂_iff⟩ := hw₂_ex
      have ho_uw₂ : 0 < orient (Q u) (Q w₂) (seg sstar) := by
        rw [hseg_eq]
        have : orient (Q u) (Q w₂) ((1 - lam) * (Q u).1 + lam * (Q v).1,
            (1 - lam) * (Q u).2 + lam * (Q v).2) =
            lam * orient (Q v) (Q u) (Q w₂) := by dsimp [orient]; ring
        rw [this]; exact mul_pos hlam0 hpos₂
      have ho_w₂v : 0 < orient (Q w₂) (Q v) (seg sstar) := by
        rw [hseg_eq]
        have : orient (Q w₂) (Q v) ((1 - lam) * (Q u).1 + lam * (Q v).1,
            (1 - lam) * (Q u).2 + lam * (Q v).2) =
            (1 - lam) * orient (Q v) (Q u) (Q w₂) := by dsimp [orient]; ring
        rw [this]; exact mul_pos (by linarith) hpos₂
      have hev1 := (hcont_or (Q u) (Q w₂)).continuousAt.eventually (lt_mem_nhds ho_uw₂)
      have hev2 := (hcont_or (Q w₂) (Q v)).continuousAt.eventually (lt_mem_nhds ho_w₂v)
      have hev := hev1.and hev2
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨ε, hε, hball⟩ := hev
      let s' := min 1 (sstar + ε / 2)
      have hs'_gt : sstar < s' := lt_min hs1 (by linarith)
      have hs'_le : s' ≤ 1 := min_le_left _ _
      have hdist : dist s' sstar < ε := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs'_gt)]
        have : s' ≤ sstar + ε / 2 := min_le_right _ _
        linarith
      obtain ⟨hu2, hv2⟩ := hball hdist
      have hvu_pos_s' : 0 < orient (Q v) (Q u) (seg s') := by
        have haff : (1 - sstar) * orient (Q u) (Q v) (seg s') =
            (s' - sstar) * orient (Q u) (Q v) X1 := by
          have hseg' : orient (Q u) (Q v) (seg s') =
              (1 - s') * orient (Q u) (Q v) X0 + s' * orient (Q u) (Q v) X1 := by
            dsimp [orient, seg]; ring
          have hsegs : orient (Q u) (Q v) (seg sstar) =
              (1 - sstar) * orient (Q u) (Q v) X0 + sstar * orient (Q u) (Q v) X1 := by
            dsimp [orient, seg]; ring
          rw [h0] at hsegs
          linear_combination (1 - sstar) * hseg' - (1 - s') * hsegs
        have h1s : 0 < 1 - sstar := by linarith
        have hds : 0 < s' - sstar := by linarith
        have huv_neg : orient (Q u) (Q v) (seg s') < 0 := by nlinarith only [haff, h1s, hds, hX1_neg]
        have hswap : orient (Q v) (Q u) (seg s') = -orient (Q u) (Q v) (seg s') := by
          dsimp [orient]; ring
        linarith
      exact hnot_gt s' hs'_gt hs'_le t₂ ht₂S ((ht₂_iff _).mpr ⟨hvu_pos_s'.le, hu2.le, hv2.le⟩)
    exact ⟨u, v, lam, huv, hnot_opp, hlam0, hlam1, hseg_eq, hX1_neg⟩
  by_cases h1 : orient (Q t.1) (Q t.2.1) (seg sstar) = 0
  · obtain ⟨u, v, lam, huv, hnot, hlam0, hlam1, hseg_eq, hX1_neg⟩ :=
      h_edge_case t.1 t.2.1 t.2.2 (by dsimp [triDirEdges]; simp) hpos_t h1 ht_edges.2.1 ht_edges.2.2
        (fun _ => triClosed_iff_edges)
    exact ⟨t, u, v, sstar, lam, htS, huv, hnot, hs0, hs1, hlam0, hlam1, hseg_eq, hX1_neg⟩
  · by_cases h2 : orient (Q t.2.1) (Q t.2.2) (seg sstar) = 0
    · obtain ⟨u, v, lam, huv, hnot, hlam0, hlam1, hseg_eq, hX1_neg⟩ :=
        h_edge_case t.2.1 t.2.2 t.1 (by dsimp [triDirEdges]; simp)
          (by rw [← orient_cyc]; exact hpos_t) h2 ht_edges.2.2 ht_edges.1
          (fun x => by rw [triClosed_iff_edges]; tauto)
      exact ⟨t, u, v, sstar, lam, htS, huv, hnot, hs0, hs1, hlam0, hlam1, hseg_eq, hX1_neg⟩
    · have h3 : orient (Q t.2.2) (Q t.1) (seg sstar) = 0 := by
        by_contra h3
        exact hnot_open (triOpen_iff_edges.mpr
          ⟨ht_edges.1.lt_of_ne' h1, ht_edges.2.1.lt_of_ne' h2, ht_edges.2.2.lt_of_ne' h3⟩)
      obtain ⟨u, v, lam, huv, hnot, hlam0, hlam1, hseg_eq, hX1_neg⟩ :=
        h_edge_case t.2.2 t.1 t.2.1 (by dsimp [triDirEdges]; simp)
          (by rw [orient_cyc]; exact hpos_t) h3 ht_edges.1 ht_edges.2.1
          (fun x => by rw [triClosed_iff_edges]; tauto)
      exact ⟨t, u, v, sstar, lam, htS, huv, hnot, hs0, hs1, hlam0, hlam1, hseg_eq, hX1_neg⟩

lemma mkEdge_map_mkEdge {n : ℕ} (e : Fin n ≃ Fin n) (a b : Fin n) :
    mkEdge (e (mkEdge a b).1) (e (mkEdge a b).2) = mkEdge (e a) (e b) := by
  by_cases h : a ≤ b
  · simp [mkEdge, h]
  · simp only [mkEdge, h, ↓reduceIte]; exact mkEdge_symm (e b) (e a)

/-- Reindex a ValidTri along a permutation e : Fin n ≃ Fin n. -/
noncomputable def ValidTri.reindex {n : ℕ} {Q : Fin n → ℝ × ℝ} (e : Fin n ≃ Fin n)
    (D : ValidTri (Q ∘ e)) : ValidTri Q := by
  let mapT : Fin n × Fin n × Fin n → Fin n × Fin n × Fin n :=
    fun t => mkTri (e t.1) (e t.2.1) (e t.2.2)
  let tris' := D.tris.image mapT
  have hmap_dir : ∀ t, triDirEdges (mapT t) = (triDirEdges t).image (fun p => (e p.1, e p.2)) := by
    intro t; dsimp [mapT]; rw [triDirEdges_mkTri]; dsimp [triDirEdges]
    ext p; simp [Finset.mem_insert, Finset.mem_singleton]
  have hmap_edges : ∀ t, triEdges (mapT t) =
      (triEdges t).image (fun p => mkEdge (e p.1) (e p.2)) := by
    intro t; dsimp [mapT]; rw [triEdges_mkTri]; dsimp [triEdges]
    ext p; simp [Finset.mem_insert, Finset.mem_singleton, mkEdge_map_mkEdge]
  have hmap_inj : Set.InjOn mapT D.tris := by
    intro t₁ ht₁ t₂ ht₂ heq
    have hdir := congrArg triDirEdges heq
    rw [hmap_dir, hmap_dir] at hdir
    have hdir' : triDirEdges t₁ = triDirEdges t₂ := by
      ext p
      have : (e p.1, e p.2) ∈ (triDirEdges t₁).image (fun q => (e q.1, e q.2)) ↔
          (e p.1, e p.2) ∈ (triDirEdges t₂).image (fun q => (e q.1, e q.2)) := by rw [hdir]
      simp only [Finset.mem_image, Prod.mk.injEq] at this
      constructor
      · intro hp; obtain ⟨q, hq, hq1, hq2⟩ := this.mp ⟨p, hp, rfl, rfl⟩
        have hqp : q = p := Prod.ext (e.injective hq1) (e.injective hq2)
        rwa [← hqp]
      · intro hp; obtain ⟨q, hq, hq1, hq2⟩ := this.mpr ⟨p, hp, rfl, rfl⟩
        have hqp : q = p := Prod.ext (e.injective hq1) (e.injective hq2)
        rwa [← hqp]
    exact D.edge_unique (t₁.1, t₁.2.1) t₁ ht₁ t₂ ht₂
      (by dsimp [triDirEdges]; simp) (by rw [← hdir']; dsimp [triDirEdges]; simp)
  have hdir_eq : dirEdgesOf tris' = (dirEdgesOf D.tris).image (fun p => (e p.1, e p.2)) := by
    ext p; simp only [dirEdgesOf, tris', Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, hp⟩
      rw [hmap_dir] at hp; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      exact ⟨q, ⟨t, ht, hq⟩, rfl⟩
    · rintro ⟨q, ⟨t, ht, hq⟩, rfl⟩
      exact ⟨mapT t, ⟨t, ht, rfl⟩, by rw [hmap_dir]; exact Finset.mem_image_of_mem _ hq⟩
  have hedges_eq : edgesOf tris' = (edgesOf D.tris).image (fun p => mkEdge (e p.1) (e p.2)) := by
    ext p; simp only [edgesOf, tris', Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, hp⟩
      rw [hmap_edges] at hp; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      exact ⟨q, ⟨t, ht, hq⟩, rfl⟩
    · rintro ⟨q, ⟨t, ht, hq⟩, rfl⟩
      exact ⟨mapT t, ⟨t, ht, rfl⟩, by rw [hmap_edges]; exact Finset.mem_image_of_mem _ hq⟩
  have hedge_inj : Set.InjOn (fun p : Fin n × Fin n => mkEdge (e p.1) (e p.2)) (edgesOf D.tris) := by
    intro p₁ hp₁ p₂ hp₂ h
    have hcanon_e : ∀ p ∈ edgesOf D.tris, p.1 ≤ p.2 := by
      intro p hp; obtain ⟨t, _, hpt⟩ := Finset.mem_biUnion.mp hp
      dsimp [triEdges] at hpt; simp only [Finset.mem_insert, Finset.mem_singleton] at hpt
      rcases hpt with rfl | rfl | rfl <;> (dsimp [mkEdge]; split_ifs with hle <;> [exact hle; exact le_of_not_ge hle])
    rw [mkEdge_eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext (e.injective h1) (e.injective h2)
    · have hle1 := hcanon_e p₁ hp₁; have hle2 := hcanon_e p₂ hp₂
      have he1 : p₁.1 = p₂.2 := e.injective h1
      have he2 : p₁.2 = p₂.1 := e.injective h2
      have h1_eq : p₁.1 = p₂.1 := le_antisymm (hle1.trans (he2 ▸ le_rfl)) (hle2.trans (he1 ▸ le_rfl))
      have h2_eq : p₁.2 = p₂.2 := he2.trans (h1_eq.symm.trans he1)
      exact Prod.ext h1_eq h2_eq
  have hhull_eq : hullDirEdges tris' = (hullDirEdges D.tris).image (fun p => (e p.1, e p.2)) := by
    ext p; simp only [hullDirEdges, Finset.mem_filter, hdir_eq, Finset.mem_image]
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, hnot⟩
      refine ⟨q, ⟨hq, fun hq' => hnot ⟨(q.2, q.1), hq', rfl⟩⟩, rfl⟩
    · rintro ⟨q, ⟨hq, hnot⟩, rfl⟩
      refine ⟨⟨q, hq, rfl⟩, ?_⟩
      rintro ⟨r, hr, hr_eq⟩
      simp only [Prod.mk.injEq] at hr_eq
      have hr1 := e.injective hr_eq.1; have hr2 := e.injective hr_eq.2
      exact hnot (by rwa [← hr1, ← hr2])
  have hinConv_iff : ∀ x, inConv Q x ↔ inConv (Q ∘ e) x := by
    intro x; constructor
    · rintro ⟨w, hw0, hw1, hx1, hx2⟩
      refine ⟨w ∘ e, fun i => hw0 (e i), ?_, ?_, ?_⟩
      · simpa using Equiv.sum_comp e w ▸ hw1
      · simpa [Function.comp] using (Equiv.sum_comp e (fun i => w i * (Q i).1)).trans hx1
      · simpa [Function.comp] using (Equiv.sum_comp e (fun i => w i * (Q i).2)).trans hx2
    · rintro ⟨w, hw0, hw1, hx1, hx2⟩
      refine ⟨w ∘ e.symm, fun i => hw0 (e.symm i), ?_, ?_, ?_⟩
      · simpa using (Equiv.sum_comp e.symm w).trans hw1
      · simpa [Function.comp] using (Equiv.sum_comp e.symm (fun i => w i * (Q (e i)).1)).trans hx1
      · simpa [Function.comp] using (Equiv.sum_comp e.symm (fun i => w i * (Q (e i)).2)).trans hx2
  have hhull_out_card : ∀ v, ((hullDirEdges tris').filter (fun d => d.1 = v)).card =
      ((hullDirEdges D.tris).filter (fun d => d.1 = e.symm v)).card := fun v => by
    refine Finset.card_bij (fun d _ => (e.symm d.1, e.symm d.2)) ?_ ?_ ?_
    · intro d hd; simp only [Finset.mem_filter, hhull_eq, Finset.mem_image] at hd ⊢
      obtain ⟨⟨p, hp, rfl⟩, hv⟩ := hd
      exact ⟨by simpa using hp, congrArg e.symm hv⟩
    · intro d₁ _ d₂ _ h; simp only [Prod.mk.injEq] at h
      exact Prod.ext (e.symm.injective h.1) (e.symm.injective h.2)
    · intro p hp; simp only [Finset.mem_filter] at hp
      refine ⟨(e p.1, e p.2), ?_, by simp⟩
      simp only [Finset.mem_filter, hhull_eq]
      exact ⟨Finset.mem_image_of_mem _ hp.1, by rw [hp.2, e.apply_symm_apply]⟩
  have hhull_in_card : ∀ v, ((hullDirEdges tris').filter (fun d => d.2 = v)).card =
      ((hullDirEdges D.tris).filter (fun d => d.2 = e.symm v)).card := fun v => by
    refine Finset.card_bij (fun d _ => (e.symm d.1, e.symm d.2)) ?_ ?_ ?_
    · intro d hd; simp only [Finset.mem_filter, hhull_eq, Finset.mem_image] at hd ⊢
      obtain ⟨⟨p, hp, rfl⟩, hv⟩ := hd
      exact ⟨by simpa using hp, congrArg e.symm hv⟩
    · intro d₁ _ d₂ _ h; simp only [Prod.mk.injEq] at h
      exact Prod.ext (e.symm.injective h.1) (e.symm.injective h.2)
    · intro p hp; simp only [Finset.mem_filter] at hp
      refine ⟨(e p.1, e p.2), ?_, by simp⟩
      simp only [Finset.mem_filter, hhull_eq]
      exact ⟨Finset.mem_image_of_mem _ hp.1, by rw [hp.2, e.apply_symm_apply]⟩
  refine ⟨tris', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
    exact mkTri_canon (D.canon a ha).2.2
  · intro x hx
    obtain ⟨t, ht, hxt⟩ := D.cover x ((hinConv_iff x).mp hx)
    refine ⟨mapT t, Finset.mem_image_of_mem _ ht, ?_⟩
    dsimp [mapT]; rw [triClosed_mkTri]; exact hxt
  · intro t₁ ht₁ t₂ ht₂ hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht₁
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ht₂
    have hab : a ≠ b := fun h => hne (by rw [h])
    dsimp [mapT]; rw [triOpen_mkTri, triOpen_mkTri]
    exact D.disjoint_open a ha b hb hab
  · intro t ht v hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
    dsimp [mapT] at hv; rw [triClosed_mkTri] at hv
    have hv' : (Q ∘ e) (e.symm v) ∈ triClosed (Q ∘ e) a := by
      dsimp [Function.comp]; rw [e.apply_symm_apply]; exact hv
    have hmem := D.no_interior_pt a ha (e.symm v) hv'
    have hverts : v = e a.1 ∨ v = e a.2.1 ∨ v = e a.2.2 := by
      rcases hmem with h | h | h
      · left; exact (e.symm_apply_eq.mp h)
      · right; left; exact (e.symm_apply_eq.mp h)
      · right; right; exact (e.symm_apply_eq.mp h)
    dsimp [mapT, mkTri]; split_ifs <;> rcases hverts with rfl | rfl | rfl <;> tauto
  · intro d t₁ ht₁ t₂ ht₂ hd₁ hd₂
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht₁
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ht₂
    rw [hmap_dir] at hd₁ hd₂
    obtain ⟨p₁, hp₁, hpe₁⟩ := Finset.mem_image.mp hd₁
    obtain ⟨p₂, hp₂, hpe₂⟩ := Finset.mem_image.mp hd₂
    have hp_eq : p₁ = p₂ := Prod.ext
      (e.injective ((Prod.mk.inj hpe₁).1.trans (Prod.mk.inj hpe₂).1.symm))
      (e.injective ((Prod.mk.inj hpe₁).2.trans (Prod.mk.inj hpe₂).2.symm))
    rw [← hp_eq] at hp₂
    rw [D.edge_unique p₁ a ha b hb hp₁ hp₂]
  · rw [Finset.card_image_of_injOn hmap_inj, hedges_eq, Finset.card_image_of_injOn hedge_inj]
    exact D.euler
  · intro t₁ ht₁ t₂ ht₂
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht₁
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ht₂
    have hpath := D.dual_conn a ha b hb
    clear ha hb ht₁ ht₂
    induction hpath with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hadj ih =>
      obtain ⟨hx, hy, d, hd1, hd2⟩ := hadj
      refine Relation.ReflTransGen.tail ih
        ⟨Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ hy, (e d.1, e d.2),
         by rw [hmap_dir]; exact Finset.mem_image_of_mem _ hd1,
         by rw [hmap_dir]; exact Finset.mem_image_of_mem _ hd2⟩
  · intro d hd w
    rw [hhull_eq] at hd
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
    simpa using D.hull_bd p hp (e.symm w)
  · intro v; rw [hhull_out_card v]; exact D.hull_out (e.symm v)
  · intro v; rw [hhull_in_card v]; exact D.hull_in (e.symm v)
  · intro v; rw [hhull_out_card v, hhull_in_card v]; exact D.hull_bal (e.symm v)

/-- Visible hull chain properties when adding a new point q separated from Q0 by vector w. -/
lemma sweep_vis_props {m : ℕ} (hm : 3 ≤ m) {Q0 : Fin m → ℝ × ℝ} (hQ0 : Function.Injective Q0)
    (D : ValidTri Q0) {q w : ℝ × ℝ} (hw : 0 < w.1 ^ 2 + w.2 ^ 2)
    (hw_pos : ∀ i : Fin m, 0 < (q.1 - (Q0 i).1) * w.1 + (q.2 - (Q0 i).2) * w.2) :
    let visEdges := (hullDirEdges D.tris).filter (fun e => orient (Q0 e.1) (Q0 e.2) q < 0)
    let visVerts := visEdges.image Prod.fst ∪ visEdges.image Prod.snd
    visEdges.Nonempty ∧
    (∃ v_min ∈ visVerts, ∃ v_max ∈ visVerts,
      v_min ≠ v_max ∧
      (∀ e ∈ visEdges, e.2 ≠ v_min ∧ e.1 ≠ v_max) ∧
      (∀ v ∈ visVerts, v ≠ v_min → ∃ u, (u, v) ∈ visEdges) ∧
      (∀ v ∈ visVerts, v ≠ v_max → ∃ u, (v, u) ∈ visEdges) ∧
      (∀ i : Fin m, 0 ≤ orient (Q0 v_min) q (Q0 i)) ∧
      (∀ i : Fin m, 0 ≤ orient q (Q0 v_max) (Q0 i)) ∧
      visVerts.card = visEdges.card + 1 ∧
      (∀ e₁ ∈ visEdges, ∀ e₂ ∈ visEdges, e₁ ≠ e₂ →
        slope q w (Q0 e₁.2) ≤ slope q w (Q0 e₂.1) ∨
        slope q w (Q0 e₂.2) ≤ slope q w (Q0 e₁.1)) ∧
      (∀ x : ℝ × ℝ, 0 < (q.1 - x.1) * w.1 + (q.2 - x.2) * w.2 →
        0 ≤ orient (Q0 v_min) q x → 0 ≤ orient q (Q0 v_max) x →
        ∃ e ∈ visEdges, 0 ≤ orient (Q0 e.1) q x ∧ 0 ≤ orient q (Q0 e.2) x)) := by
  intro visEdges visVerts
  -- Step 1: visEdges.Nonempty via ray_exits_tri_set
  have hq_not_conv : ¬ inConv Q0 q := by
    rintro ⟨c, hc0, hc1, hcx, hcy⟩
    have hdot : 0 < ∑ i : Fin m, c i * ((q.1 - (Q0 i).1) * w.1 + (q.2 - (Q0 i).2) * w.2) := by
      have hex : ∃ i : Fin m, 0 < c i := by
        by_contra hall; push Not at hall
        have h0 : ∑ i : Fin m, c i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (hall i) (hc0 i)
        linarith
      obtain ⟨i₀, hi₀⟩ := hex
      calc 0 < c i₀ * ((q.1 - (Q0 i₀).1) * w.1 + (q.2 - (Q0 i₀).2) * w.2) := mul_pos hi₀ (hw_pos i₀)
        _ ≤ _ := Finset.single_le_sum (fun i _ => mul_nonneg (hc0 i) (hw_pos i).le) (Finset.mem_univ i₀)
    have hzero : ∑ i : Fin m, c i * ((q.1 - (Q0 i).1) * w.1 + (q.2 - (Q0 i).2) * w.2) = 0 := by
      have hx : ∑ i : Fin m, c i * (q.1 - (Q0 i).1) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hc1, one_mul, hcx, sub_self]
      have hy : ∑ i : Fin m, c i * (q.2 - (Q0 i).2) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hc1, one_mul, hcy, sub_self]
      have : ∑ i : Fin m, c i * ((q.1 - (Q0 i).1) * w.1 + (q.2 - (Q0 i).2) * w.2) =
          (∑ i : Fin m, c i * (q.1 - (Q0 i).1)) * w.1 + (∑ i : Fin m, c i * (q.2 - (Q0 i).2)) * w.2 := by
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [this, hx, hy]; ring
    linarith
  have hvis_ne : visEdges.Nonempty := by
    obtain ⟨t0, ht0, _⟩ := D.cover (Q0 ⟨0, by omega⟩) (mem_inConv_pt Q0 _)
    have hpos0 := (D.canon t0 ht0).2.2
    let X0 : ℝ × ℝ := (((Q0 t0.1).1 + (Q0 t0.2.1).1 + (Q0 t0.2.2).1) / 3,
                        ((Q0 t0.1).2 + (Q0 t0.2.1).2 + (Q0 t0.2.2).2) / 3)
    have hX0_open : X0 ∈ triOpen Q0 t0 := by
      rw [triOpen_iff_edges]
      have h1 : orient (Q0 t0.1) (Q0 t0.2.1) X0 = orient (Q0 t0.1) (Q0 t0.2.1) (Q0 t0.2.2) / 3 := by
        dsimp [orient, X0]; ring
      have h2 : orient (Q0 t0.2.1) (Q0 t0.2.2) X0 = orient (Q0 t0.1) (Q0 t0.2.1) (Q0 t0.2.2) / 3 := by
        dsimp [orient, X0]; ring
      have h3 : orient (Q0 t0.2.2) (Q0 t0.1) X0 = orient (Q0 t0.1) (Q0 t0.2.1) (Q0 t0.2.2) / 3 := by
        dsimp [orient, X0]; ring
      exact ⟨by linarith, by linarith, by linarith⟩
    have hX0_ne_q : X0 ≠ q := fun h => hq_not_conv (h ▸ triClosed_subset_inConv (D.canon t0 ht0).2.2
      (triClosed_iff_edges.mpr (by have := triOpen_iff_edges.mp hX0_open; exact ⟨this.1.le, this.2.1.le, this.2.2.le⟩)))
    have hq_ne : ∀ v : Fin m, Q0 v ≠ q := fun v h => hq_not_conv (h ▸ mem_inConv_pt Q0 v)
    obtain ⟨X0', hX0'_open, _, havoid⟩ := exists_avoiding_pt hX0_open hX0_ne_q hq_ne
      (P := fun _ => True) ⟨1, one_pos, fun _ _ _ => trivial⟩
    have hX0'_cl : X0' ∈ triClosed Q0 t0 := by
      have := triOpen_iff_edges.mp hX0'_open
      exact triClosed_iff_edges.mpr ⟨this.1.le, this.2.1.le, this.2.2.le⟩
    have hq_not_tri : ∀ t ∈ D.tris, q ∉ triClosed Q0 t := fun t ht hmem =>
      hq_not_conv (triClosed_subset_inConv (D.canon t ht).2.2 hmem)
    obtain ⟨t, u, v, _, _, ht, huv, hnot_opp, _, _, _, _, _, hneg⟩ :=
      ray_exits_tri_set D D.tris (Finset.Subset.refl _) ⟨t0, ht0, hX0'_cl⟩ hq_not_tri havoid
    refine ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, hnot_opp⟩, hneg⟩⟩
    exact Finset.mem_biUnion.mpr ⟨t, ht, huv⟩
  -- Helper: equal slope + visible edge out or in forces equality
  have hcol_ray_eq : ∀ u₁ u₂ : Fin m, slope q w (Q0 u₁) = slope q w (Q0 u₂) →
      (∃ v₁, (u₁, v₁) ∈ visEdges ∨ (v₁, u₁) ∈ visEdges) →
      (∃ v₂, (u₂, v₂) ∈ visEdges ∨ (v₂, u₂) ∈ visEdges) → u₁ = u₂ := by
    intro u₁ u₂ hseq ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩
    let d₁ := (q.1 - (Q0 u₁).1) * w.1 + (q.2 - (Q0 u₁).2) * w.2
    let d₂ := (q.1 - (Q0 u₂).1) * w.1 + (q.2 - (Q0 u₂).2) * w.2
    have hd₁ : 0 < d₁ := hw_pos u₁
    have hd₂ : 0 < d₂ := hw_pos u₂
    have hcross : ((q.1 - (Q0 u₁).1) * w.2 - (q.2 - (Q0 u₁).2) * w.1) * d₂ =
        ((q.1 - (Q0 u₂).1) * w.2 - (q.2 - (Q0 u₂).2) * w.1) * d₁ := by
      dsimp [slope] at hseq
      exact (div_eq_div_iff hd₁.ne' hd₂.ne').mp hseq
    have hvec1 : (q.1 - (Q0 u₁).1) * d₂ = (q.1 - (Q0 u₂).1) * d₁ := by
      have hid : ((q.1 - (Q0 u₁).1) * d₂ - (q.1 - (Q0 u₂).1) * d₁) * (w.1 ^ 2 + w.2 ^ 2) =
          w.2 * (((q.1 - (Q0 u₁).1) * w.2 - (q.2 - (Q0 u₁).2) * w.1) * d₂ -
                 ((q.1 - (Q0 u₂).1) * w.2 - (q.2 - (Q0 u₂).2) * w.1) * d₁) := by
        dsimp [d₁, d₂]; ring
      rw [hcross, sub_self, mul_zero] at hid
      linarith [(mul_eq_zero.mp hid).resolve_right hw.ne']
    have hvec2 : (q.2 - (Q0 u₁).2) * d₂ = (q.2 - (Q0 u₂).2) * d₁ := by
      have hid : ((q.2 - (Q0 u₁).2) * d₂ - (q.2 - (Q0 u₂).2) * d₁) * (w.1 ^ 2 + w.2 ^ 2) =
          -w.1 * (((q.1 - (Q0 u₁).1) * w.2 - (q.2 - (Q0 u₁).2) * w.1) * d₂ -
                  ((q.1 - (Q0 u₂).1) * w.2 - (q.2 - (Q0 u₂).2) * w.1) * d₁) := by
        dsimp [d₁, d₂]; ring
      rw [hcross, sub_self, mul_zero] at hid
      linarith [(mul_eq_zero.mp hid).resolve_right hw.ne']
    rcases lt_trichotomy d₁ d₂ with hlt | heq | hgt
    · exfalso
      let t := 1 - d₁ / d₂
      have ht0 : 0 < t := by dsimp [t]; rw [sub_pos, div_lt_one hd₂]; exact hlt
      have hQ1 : Q0 u₁ = ((1 - t) * (Q0 u₂).1 + t * q.1, (1 - t) * (Q0 u₂).2 + t * q.2) := by
        dsimp [t]; apply Prod.ext
        · field_simp [hd₂.ne']; linarith [hvec1]
        · field_simp [hd₂.ne']; linarith [hvec2]
      rcases hv₂ with h2 | h2
      · have hbd := D.hull_bd (u₂, v₂) (Finset.mem_filter.mp h2).1 u₁
        have hneg := (Finset.mem_filter.mp h2).2
        rw [hQ1, orient_convex_right, orient_self_outer, mul_zero, zero_add] at hbd
        nlinarith only [hbd, hneg, ht0]
      · have hbd := D.hull_bd (v₂, u₂) (Finset.mem_filter.mp h2).1 u₁
        have hneg := (Finset.mem_filter.mp h2).2
        rw [hQ1, orient_convex_right, orient_self_right, mul_zero, zero_add] at hbd
        nlinarith only [hbd, hneg, ht0]
    · apply hQ0
      apply Prod.ext
      · rw [heq] at hvec1; nlinarith only [hvec1, hd₂]
      · rw [heq] at hvec2; nlinarith only [hvec2, hd₂]
    · exfalso
      let t := 1 - d₂ / d₁
      have ht0 : 0 < t := by dsimp [t]; rw [sub_pos, div_lt_one hd₁]; exact hgt
      have hQ2 : Q0 u₂ = ((1 - t) * (Q0 u₁).1 + t * q.1, (1 - t) * (Q0 u₁).2 + t * q.2) := by
        dsimp [t]; apply Prod.ext
        · field_simp [hd₁.ne']; linarith [hvec1]
        · field_simp [hd₁.ne']; linarith [hvec2]
      rcases hv₁ with h1 | h1
      · have hbd := D.hull_bd (u₁, v₁) (Finset.mem_filter.mp h1).1 u₂
        have hneg := (Finset.mem_filter.mp h1).2
        rw [hQ2, orient_convex_right, orient_self_outer, mul_zero, zero_add] at hbd
        nlinarith only [hbd, hneg, ht0]
      · have hbd := D.hull_bd (v₁, u₁) (Finset.mem_filter.mp h1).1 u₂
        have hneg := (Finset.mem_filter.mp h1).2
        rw [hQ2, orient_convex_right, orient_self_right, mul_zero, zero_add] at hbd
        nlinarith only [hbd, hneg, ht0]
  -- Helper: any source in visVerts is global min of slope; any sink is global max
  have hsource_min : ∀ v ∈ visVerts, (∀ u, (u, v) ∉ visEdges) →
      ∀ i : Fin m, orient (Q0 v) (Q0 i) q ≤ 0 := by
    intro v hv hno_in i
    have hv_out : ∃ w₁, (v, w₁) ∈ visEdges := by
      rcases Finset.mem_union.mp hv with h1 | h2
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h1; exact ⟨e.2, he⟩
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h2; exact (hno_in e.1 he).elim
    obtain ⟨w₁, hw₁⟩ := hv_out
    have hbal := D.hull_bal v
    have hpos_out : 0 < ((hullDirEdges D.tris).filter (fun e => e.1 = v)).card :=
      Finset.card_pos.mpr ⟨(v, w₁), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw₁).1, rfl⟩⟩
    rw [hbal] at hpos_out
    obtain ⟨e_in, he_in⟩ := Finset.card_pos.mp hpos_out
    simp only [Finset.mem_filter] at he_in
    have he_in_eq : (e_in.1, v) ∈ hullDirEdges D.tris :=
      (Prod.ext rfl he_in.2.symm : (e_in.1, v) = e_in) ▸ he_in.1
    have hnonneg_in : 0 ≤ orient (Q0 e_in.1) (Q0 v) q := by
      by_contra hlt; push Not at hlt
      exact hno_in e_in.1 (Finset.mem_filter.mpr ⟨he_in_eq, hlt⟩)
    exact local_min_global (D.hull_bd _ he_in_eq w₁) (D.hull_bd _ he_in_eq i)
      (D.hull_bd _ (Finset.mem_filter.mp hw₁).1 i) hnonneg_in (Finset.mem_filter.mp hw₁).2
      (hull_collinear_pos hQ0 D he_in_eq (Finset.mem_filter.mp hw₁).1)
  have hsink_max : ∀ v ∈ visVerts, (∀ u, (v, u) ∉ visEdges) →
      ∀ i : Fin m, 0 ≤ orient (Q0 v) (Q0 i) q := by
    intro v hv hno_out i
    have hv_in : ∃ u₁, (u₁, v) ∈ visEdges := by
      rcases Finset.mem_union.mp hv with h1 | h2
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h1; exact (hno_out e.2 he).elim
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h2; exact ⟨e.1, he⟩
    obtain ⟨u₁, hu₁⟩ := hv_in
    have hbal := D.hull_bal v
    have hpos_in : 0 < ((hullDirEdges D.tris).filter (fun e => e.2 = v)).card :=
      Finset.card_pos.mpr ⟨(u₁, v), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu₁).1, rfl⟩⟩
    rw [← hbal] at hpos_in
    obtain ⟨e_out, he_out⟩ := Finset.card_pos.mp hpos_in
    simp only [Finset.mem_filter] at he_out
    have he_out_eq : (v, e_out.2) ∈ hullDirEdges D.tris :=
      (Prod.ext he_out.2.symm rfl : (v, e_out.2) = e_out) ▸ he_out.1
    have hnonneg_out : 0 ≤ orient (Q0 v) (Q0 e_out.2) q := by
      by_contra hlt; push Not at hlt
      exact hno_out e_out.2 (Finset.mem_filter.mpr ⟨he_out_eq, hlt⟩)
    exact local_max_global (D.hull_bd _ (Finset.mem_filter.mp hu₁).1 e_out.2)
      (D.hull_bd _ (Finset.mem_filter.mp hu₁).1 i) (D.hull_bd _ he_out_eq i)
      (Finset.mem_filter.mp hu₁).2 hnonneg_out
      (hull_collinear_pos hQ0 D (Finset.mem_filter.mp hu₁).1 he_out_eq)
  have hvisVerts_ne : visVerts.Nonempty := by
    obtain ⟨e, he⟩ := hvis_ne
    exact ⟨e.1, Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)⟩
  obtain ⟨v_min, hv_min, hv_min_le⟩ := Finset.exists_min_image visVerts (fun v => slope q w (Q0 v)) hvisVerts_ne
  obtain ⟨v_max, hv_max, hv_max_ge⟩ := Finset.exists_max_image visVerts (fun v => slope q w (Q0 v)) hvisVerts_ne
  have hno_in_min : ∀ u, (u, v_min) ∉ visEdges := by
    intro u hu
    have hlt := (slope_lt_iff_orient hw (hw_pos u) (hw_pos v_min)).mpr (Finset.mem_filter.mp hu).2
    have hle := hv_min_le u (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hu))
    linarith
  have hno_out_max : ∀ u, (v_max, u) ∉ visEdges := by
    intro u hu
    have hlt := (slope_lt_iff_orient hw (hw_pos v_max) (hw_pos u)).mpr (Finset.mem_filter.mp hu).2
    have hle := hv_max_ge u (Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hu))
    linarith
  have hv_mem_vis : ∀ v ∈ visVerts, ∃ u, (v, u) ∈ visEdges ∨ (u, v) ∈ visEdges := fun v hv => by
    rcases Finset.mem_union.mp hv with h1 | h2
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h1; exact ⟨e.2, Or.inl he⟩
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h2; exact ⟨e.1, Or.inr he⟩
  have huniq_src : ∀ v ∈ visVerts, v ≠ v_min → ∃ u, (u, v) ∈ visEdges := by
    intro v hv hne; by_contra hno; push Not at hno
    have h1 := (slope_le_iff_orient hw (hw_pos v) (hw_pos v_min)).mpr (hsource_min v hv hno v_min)
    have h2 := hv_min_le v hv
    exact hne (hcol_ray_eq v v_min (le_antisymm h1 h2) (hv_mem_vis v hv) (hv_mem_vis v_min hv_min))
  have huniq_snk : ∀ v ∈ visVerts, v ≠ v_max → ∃ u, (v, u) ∈ visEdges := by
    intro v hv hne; by_contra hno; push Not at hno
    have h1 := (slope_le_iff_orient hw (hw_pos v_max) (hw_pos v)).mpr
      (by have := hsink_max v hv hno v_max; dsimp [orient] at *; linarith)
    have h2 := hv_max_ge v hv
    exact hne (hcol_ray_eq v v_max (le_antisymm h2 h1) (hv_mem_vis v hv) (hv_mem_vis v_max hv_max))
  have hv_ne : v_min ≠ v_max := by
    intro heq
    obtain ⟨e, he⟩ := hvis_ne
    have h1 := hv_min_le e.1 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he))
    have h2 := hv_max_ge e.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he))
    have hlt := (slope_lt_iff_orient hw (hw_pos e.1) (hw_pos e.2)).mpr (Finset.mem_filter.mp he).2
    rw [heq] at h1; linarith
  have hcard : visVerts.card = visEdges.card + 1 := by
    have hbij : visEdges.card = (visVerts.erase v_min).card := by
      refine Finset.card_bij (fun e _ => e.2) ?_ ?_ ?_
      · intro e he
        exact Finset.mem_erase.mpr ⟨fun h => hno_in_min e.1 (h ▸ he),
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)⟩
      · intro e₁ he₁ e₂ he₂ heq
        have hcard1 := D.hull_in e₁.2
        rw [Finset.card_le_one] at hcard1
        exact hcard1 e₁ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he₁).1, rfl⟩)
          e₂ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he₂).1, heq.symm⟩)
      · intro v hv
        obtain ⟨hne, hv_mem⟩ := Finset.mem_erase.mp hv
        obtain ⟨u, hu⟩ := huniq_src v hv_mem hne
        exact ⟨(u, v), hu, rfl⟩
    rw [hbij, Finset.card_erase_add_one hv_min]
  -- Disjoint open slope intervals
  have hdisj : ∀ e₁ ∈ visEdges, ∀ e₂ ∈ visEdges, e₁ ≠ e₂ →
      slope q w (Q0 e₁.2) ≤ slope q w (Q0 e₂.1) ∨
      slope q w (Q0 e₂.2) ≤ slope q w (Q0 e₁.1) := by
    have haux : ∀ e₁ ∈ visEdges, ∀ e₂ ∈ visEdges, e₁ ≠ e₂ →
        slope q w (Q0 e₁.1) ≤ slope q w (Q0 e₂.1) →
        slope q w (Q0 e₁.2) ≤ slope q w (Q0 e₂.1) := by
      intro e₁ he₁ e₂ he₂ hne hle
      by_contra hlt; push Not at hlt
      rcases hle.eq_or_lt with heq | hlt1
      · have hu_eq : e₁.1 = e₂.1 := hcol_ray_eq e₁.1 e₂.1 heq ⟨e₁.2, Or.inl he₁⟩ ⟨e₂.2, Or.inl he₂⟩
        have hcard1 := D.hull_out e₁.1
        rw [Finset.card_le_one] at hcard1
        exact hne (hcard1 e₁ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he₁).1, rfl⟩)
          e₂ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he₂).1, hu_eq.symm⟩))
      · have hα : 0 < orient (Q0 e₁.1) q (Q0 e₂.1) := by
          have := (slope_lt_iff_orient hw (hw_pos e₁.1) (hw_pos e₂.1)).mp hlt1
          rw [orient_swap]; linarith
        have hβ : 0 < orient q (Q0 e₁.2) (Q0 e₂.1) := by
          have := (slope_lt_iff_orient hw (hw_pos e₂.1) (hw_pos e₁.2)).mp hlt
          dsimp [orient] at *; linarith
        have hγ : 0 ≤ orient (Q0 e₁.1) (Q0 e₁.2) (Q0 e₂.1) :=
          D.hull_bd e₁ (Finset.mem_filter.mp he₁).1 e₂.1
        have hδ : 0 < -orient (Q0 e₁.1) (Q0 e₁.2) q := neg_pos.mpr (Finset.mem_filter.mp he₁).2
        set α := orient (Q0 e₁.1) q (Q0 e₂.1)
        set β := orient q (Q0 e₁.2) (Q0 e₂.1)
        set γ := orient (Q0 e₁.1) (Q0 e₁.2) (Q0 e₂.1)
        set δ := -orient (Q0 e₁.1) (Q0 e₁.2) q
        have hsum : α + β = γ + δ := by
          dsimp [α, β, γ, δ, orient]; ring
        have hab : 0 < α + β := by linarith
        let P : ℝ × ℝ := ((β / (α + β)) * (Q0 e₁.1).1 + (α / (α + β)) * (Q0 e₁.2).1,
                           (β / (α + β)) * (Q0 e₁.1).2 + (α / (α + β)) * (Q0 e₁.2).2)
        have hP_conv : P = ((δ / (δ + γ)) * (Q0 e₂.1).1 + (γ / (δ + γ)) * q.1,
                            (δ / (δ + γ)) * (Q0 e₂.1).2 + (γ / (δ + γ)) * q.2) := by
          have hcram := orient_cramer (Q0 e₁.1) (Q0 e₁.2) q (Q0 e₂.1)
          have h1 : orient (Q0 e₂.1) (Q0 e₁.2) q = -β := by dsimp [β, orient]; ring
          have h2 : orient (Q0 e₁.1) (Q0 e₂.1) q = -α := by dsimp [α, orient]; ring
          have hdg : δ + γ = α + β := by linarith
          have hc1 := hcram.1; have hc2 := hcram.2
          rw [h1, h2] at hc1 hc2
          dsimp [P]; rw [hdg]; apply Prod.ext
          · field_simp [hab.ne']; dsimp [γ, δ] at *; linarith
          · field_simp [hab.ne']; dsimp [γ, δ] at *; linarith
        rcases hγ.eq_or_lt with hγ0 | hγ_pos
        · have hPQ : P = Q0 e₂.1 := by
            rw [hP_conv, ← hγ0, add_zero, div_self hδ.ne', zero_div]
            exact Prod.ext (by ring) (by ring)
          have hmem_dir : e₁ ∈ dirEdgesOf D.tris := (Finset.mem_filter.mp (Finset.mem_filter.mp he₁).1).1
          obtain ⟨t₁, ht₁, he₁_t⟩ := Finset.mem_biUnion.mp hmem_dir
          have hcan₁ := D.canon t₁ ht₁
          have hP_in_t₁ : Q0 e₂.1 ∈ triClosed Q0 t₁ := by
            rw [← hPQ, triClosed_iff_edges]
            have hmem_seg : ∀ a b : ℝ × ℝ, 0 ≤ orient a b (Q0 e₁.1) → 0 ≤ orient a b (Q0 e₁.2) →
                0 ≤ orient a b P := fun a b ha hb => by
              have h1 : orient a b P = (β / (α + β)) * orient a b (Q0 e₁.1) +
                  (α / (α + β)) * orient a b (Q0 e₁.2) := by
                have heq1 : β / (α + β) = 1 - α / (α + β) := by field_simp [hab.ne']; ring
                dsimp [P]; rw [heq1, orient_convex_right]
              rw [h1]; exact add_nonneg (mul_nonneg (div_nonneg hβ.le hab.le) ha)
                (mul_nonneg (div_nonneg hα.le hab.le) hb)
            have ht1_v : Q0 t₁.1 ∈ triClosed Q0 t₁ ∧ Q0 t₁.2.1 ∈ triClosed Q0 t₁ ∧ Q0 t₁.2.2 ∈ triClosed Q0 t₁ := by
              refine ⟨triClosed_iff_edges.mpr ⟨by rw [orient_self_outer], by rw [← orient_cyc]; exact hcan₁.2.2.le, by rw [orient_self_right]⟩,
                      triClosed_iff_edges.mpr ⟨by rw [orient_self_right], by rw [orient_self_outer], by rw [orient_cyc]; exact hcan₁.2.2.le⟩,
                      triClosed_iff_edges.mpr ⟨hcan₁.2.2.le, by rw [orient_self_right], by rw [orient_self_outer]⟩⟩
            have hv1 : Q0 e₁.1 ∈ triClosed Q0 t₁ := by
              dsimp [triDirEdges] at he₁_t; simp only [Finset.mem_insert, Finset.mem_singleton] at he₁_t
              rcases he₁_t with h | h | h <;> rw [h]
              · exact ht1_v.1
              · exact ht1_v.2.1
              · exact ht1_v.2.2
            have hv2 : Q0 e₁.2 ∈ triClosed Q0 t₁ := by
              dsimp [triDirEdges] at he₁_t; simp only [Finset.mem_insert, Finset.mem_singleton] at he₁_t
              rcases he₁_t with h | h | h <;> rw [h]
              · exact ht1_v.2.1
              · exact ht1_v.2.2
              · exact ht1_v.1
            rw [triClosed_iff_edges] at hv1 hv2
            exact ⟨hmem_seg _ _ hv1.1 hv2.1, hmem_seg _ _ hv1.2.1 hv2.2.1, hmem_seg _ _ hv1.2.2 hv2.2.2⟩
          have hvert := D.no_interior_pt t₁ ht₁ e₂.1 hP_in_t₁
          have hγ0' : orient (Q0 e₁.1) (Q0 e₁.2) (Q0 e₂.1) = 0 := hγ0.symm
          dsimp [triDirEdges] at he₁_t; simp only [Finset.mem_insert, Finset.mem_singleton] at he₁_t
          rcases he₁_t with h | h | h <;> rcases hvert with hv | hv | hv
          · rw [hv, ← (Prod.mk.inj h).1] at hlt1; exact lt_irrefl _ hlt1
          · rw [hv, ← (Prod.mk.inj h).2] at hlt; exact lt_irrefl _ hlt
          · rw [hv, (Prod.mk.inj h).1, (Prod.mk.inj h).2] at hγ0'; linarith [hcan₁.2.2]
          · rw [hv, (Prod.mk.inj h).1, (Prod.mk.inj h).2] at hγ0'
            have : orient (Q0 t₁.2.1) (Q0 t₁.2.2) (Q0 t₁.1) = orient (Q0 t₁.1) (Q0 t₁.2.1) (Q0 t₁.2.2) := by
              dsimp [orient]; ring
            linarith [hcan₁.2.2]
          · rw [hv, ← (Prod.mk.inj h).1] at hlt1; exact lt_irrefl _ hlt1
          · rw [hv, ← (Prod.mk.inj h).2] at hlt; exact lt_irrefl _ hlt
          · rw [hv, ← (Prod.mk.inj h).2] at hlt; exact lt_irrefl _ hlt
          · rw [hv, (Prod.mk.inj h).1, (Prod.mk.inj h).2] at hγ0'
            have : orient (Q0 t₁.2.2) (Q0 t₁.1) (Q0 t₁.2.1) = orient (Q0 t₁.1) (Q0 t₁.2.1) (Q0 t₁.2.2) := by
              dsimp [orient]; ring
            linarith [hcan₁.2.2]
          · rw [hv, ← (Prod.mk.inj h).1] at hlt1; exact lt_irrefl _ hlt1
        · have hbd1 := D.hull_bd e₂ (Finset.mem_filter.mp he₂).1 e₁.1
          have hbd2 := D.hull_bd e₂ (Finset.mem_filter.mp he₂).1 e₁.2
          have hP_ge : 0 ≤ orient (Q0 e₂.1) (Q0 e₂.2) P := by
            have heq1 : β / (α + β) = 1 - α / (α + β) := by field_simp [hab.ne']; ring
            dsimp [P]; rw [heq1, orient_convex_right]
            exact add_nonneg (mul_nonneg (by rw [← heq1]; exact div_nonneg hβ.le hab.le) hbd1)
              (mul_nonneg (div_nonneg hα.le hab.le) hbd2)
          have hP_lt : orient (Q0 e₂.1) (Q0 e₂.2) P < 0 := by
            have hdg : 0 < δ + γ := by linarith
            have heq1 : δ / (δ + γ) = 1 - γ / (δ + γ) := by field_simp [hdg.ne']; ring
            rw [hP_conv, heq1, orient_convex_right, orient_self_outer, mul_zero, zero_add]
            exact mul_neg_of_pos_of_neg (div_pos hγ_pos hdg) (Finset.mem_filter.mp he₂).2
          linarith
    intro e₁ he₁ e₂ he₂ hne
    rcases le_total (slope q w (Q0 e₁.1)) (slope q w (Q0 e₂.1)) with h | h
    · exact Or.inl (haux e₁ he₁ e₂ he₂ hne h)
    · exact Or.inr (haux e₂ he₂ e₁ he₁ hne.symm h)
  -- Covering wedge lookup
  have hwedge : ∀ x : ℝ × ℝ, 0 < (q.1 - x.1) * w.1 + (q.2 - x.2) * w.2 →
      0 ≤ orient (Q0 v_min) q x → 0 ≤ orient q (Q0 v_max) x →
      ∃ e ∈ visEdges, 0 ≤ orient (Q0 e.1) q x ∧ 0 ≤ orient q (Q0 e.2) x := by
    intro x hwx hmin_x hmax_x
    have hsl_min : slope q w (Q0 v_min) ≤ slope q w x :=
      (slope_le_iff_orient hw (hw_pos v_min) hwx).mpr (by rw [orient_swap]; linarith)
    have hsl_max : slope q w x ≤ slope q w (Q0 v_max) :=
      (slope_le_iff_orient hw hwx (hw_pos v_max)).mpr (by rw [← orient_cyc, orient_swap]; linarith)
    let Sx := visEdges.filter (fun e => slope q w (Q0 e.1) ≤ slope q w x)
    have hSx_ne : Sx.Nonempty := by
      obtain ⟨u, hu⟩ := huniq_snk v_min hv_min hv_ne
      exact ⟨(v_min, u), Finset.mem_filter.mpr ⟨hu, hsl_min⟩⟩
    obtain ⟨e, heSx, he_max⟩ := Finset.exists_max_image Sx (fun e => slope q w (Q0 e.1)) hSx_ne
    obtain ⟨he_vis, he1_le⟩ := Finset.mem_filter.mp heSx
    have he2_ge : slope q w x ≤ slope q w (Q0 e.2) := by
      by_contra hlt; push Not at hlt
      have hne_max : e.2 ≠ v_max := fun h => by rw [h] at hlt; linarith
      obtain ⟨u, hu⟩ := huniq_snk e.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he_vis)) hne_max
      have hmem : (e.2, u) ∈ Sx := Finset.mem_filter.mpr ⟨hu, hlt.le⟩
      have hstep := he_max (e.2, u) hmem
      have hinc := (slope_lt_iff_orient hw (hw_pos e.1) (hw_pos e.2)).mpr (Finset.mem_filter.mp he_vis).2
      linarith
    refine ⟨e, he_vis, ?_, ?_⟩
    · have := (slope_le_iff_orient hw (hw_pos e.1) hwx).mp he1_le
      rw [orient_swap]; linarith
    · have := (slope_le_iff_orient hw hwx (hw_pos e.2)).mp he2_ge
      dsimp [orient] at *; linarith
  refine ⟨hvis_ne, v_min, hv_min, v_max, hv_max, hv_ne,
    fun e he => ⟨fun h => hno_in_min e.1 (h ▸ he), fun h => hno_out_max e.2 (h ▸ he)⟩,
    huniq_src, huniq_snk,
    fun i => by have := hsource_min v_min hv_min hno_in_min i; rw [orient_swap]; linarith,
    fun i => by have := hsink_max v_max hv_max hno_out_max i; rw [orient_cyc]; exact this,
    hcard, hdisj, hwedge⟩

lemma mkEdge_castSucc {m : ℕ} (a b : Fin m) :
    mkEdge a.castSucc b.castSucc = ((mkEdge a b).1.castSucc, (mkEdge a b).2.castSucc) := by
  by_cases h : a ≤ b <;> simp [mkEdge, h, Fin.castSucc_le_castSucc_iff]

lemma mkTri_mem_verts {n : ℕ} {a b c v : Fin n} (h : v = a ∨ v = b ∨ v = c) :
    v = (mkTri a b c).1 ∨ v = (mkTri a b c).2.1 ∨ v = (mkTri a b c).2.2 := by
  dsimp [mkTri]; split_ifs <;> rcases h with rfl | rfl | rfl <;> tauto

set_option maxHeartbeats 600000 in
/-- Sweep-line inductive step: extend ValidTri on Fin m to Fin (m + 1) in lex order. -/
lemma sweep_step_validTri {m : ℕ} (hm : 3 ≤ m) (Q : Fin (m + 1) → ℝ × ℝ)
    (hlex : ∀ i j : Fin (m + 1), i < j → lexLt (Q i) (Q j))
    (D : ValidTri (fun i : Fin m => Q i.castSucc)) :
    Nonempty (ValidTri Q) := by
  let Q0 : Fin m → ℝ × ℝ := fun i => Q i.castSucc
  let q : ℝ × ℝ := Q (Fin.last m)
  have hQ_inj : Function.Injective Q := by
    intro i j hij
    rcases lt_trichotomy i j with h | h | h
    · have := hlex i j h; rw [hij] at this; rcases this with h1 | ⟨_, h2⟩ <;> linarith
    · exact h
    · have := hlex j i h; rw [hij] at this; rcases this with h1 | ⟨_, h2⟩ <;> linarith
  have hQ0_inj : Function.Injective Q0 := fun i j h => Fin.castSucc_injective m (hQ_inj h)
  obtain ⟨w, hw, hw_pos⟩ := exists_sep_vec Q0 q
    (fun i => hlex i.castSucc (Fin.last m) (Fin.castSucc_lt_last i))
  have hq_not_conv : ¬ inConv Q0 q := by
    rintro ⟨c, hc0, hc1, hcx, hcy⟩
    have hex : ∃ i : Fin m, 0 < c i := by
      by_contra hall; push Not at hall
      have h0 : ∑ i : Fin m, c i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (hall i) (hc0 i)
      linarith
    obtain ⟨i₀, hi₀⟩ := hex
    have hdot : 0 < ∑ i : Fin m, c i * ((q.1 - (Q0 i).1) * w.1 + (q.2 - (Q0 i).2) * w.2) :=
      lt_of_lt_of_le (mul_pos hi₀ (hw_pos i₀))
        (Finset.single_le_sum (fun i _ => mul_nonneg (hc0 i) (hw_pos i).le) (Finset.mem_univ i₀))
    have hzero : ∑ i : Fin m, c i * ((q.1 - (Q0 i).1) * w.1 + (q.2 - (Q0 i).2) * w.2) = 0 := by
      have hx : ∑ i : Fin m, c i * (q.1 - (Q0 i).1) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hc1, one_mul, hcx, sub_self]
      have hy : ∑ i : Fin m, c i * (q.2 - (Q0 i).2) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hc1, one_mul, hcy, sub_self]
      have hsp : ∑ i : Fin m, c i * ((q.1 - (Q0 i).1) * w.1 + (q.2 - (Q0 i).2) * w.2) =
          (∑ i : Fin m, c i * (q.1 - (Q0 i).1)) * w.1 + (∑ i : Fin m, c i * (q.2 - (Q0 i).2)) * w.2 := by
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsp, hx, hy]; ring
    linarith
  let visEdges := (hullDirEdges D.tris).filter (fun e => orient (Q0 e.1) (Q0 e.2) q < 0)
  let visVerts := visEdges.image Prod.fst ∪ visEdges.image Prod.snd
  obtain ⟨hvis_ne, v_min, hv_min, v_max, hv_max, hv_ne, hno_minmax, huniq_src, huniq_snk,
    hmin_bd, hmax_bd, hcard_vis, hdisj_slope, hwedge⟩ := sweep_vis_props hm hQ0_inj D hw hw_pos
  let liftT : Fin m × Fin m × Fin m → Fin (m + 1) × Fin (m + 1) × Fin (m + 1) :=
    fun t => (t.1.castSucc, t.2.1.castSucc, t.2.2.castSucc)
  let newTri : Fin m × Fin m → Fin (m + 1) × Fin (m + 1) × Fin (m + 1) :=
    fun e => mkTri e.1.castSucc (Fin.last m) e.2.castSucc
  let oldTris := D.tris.image liftT
  let newTris := visEdges.image newTri
  let tris' := oldTris ∪ newTris
  have hlift_inj : Function.Injective liftT := fun a b h => by
    dsimp [liftT] at h
    exact Prod.ext (Fin.castSucc_injective m (Prod.mk.inj h).1)
      (Prod.ext (Fin.castSucc_injective m (Prod.mk.inj (Prod.mk.inj h).2).1)
        (Fin.castSucc_injective m (Prod.mk.inj (Prod.mk.inj h).2).2))
  have hnew_inj : Set.InjOn newTri visEdges := by
    intro e₁ he₁ e₂ he₂ heq
    have hdir := congrArg triDirEdges heq
    dsimp [newTri] at hdir
    rw [triDirEdges_mkTri, triDirEdges_mkTri] at hdir
    have hmem : (e₁.2.castSucc, e₁.1.castSucc) ∈
        ({(e₂.1.castSucc, Fin.last m), (Fin.last m, e₂.2.castSucc), (e₂.2.castSucc, e₂.1.castSucc)} :
          Finset (Fin (m + 1) × Fin (m + 1))) := by
      rw [← hdir]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h1, h2⟩
    · exact ((Fin.castSucc_lt_last _).ne h).elim
    · exact ((Fin.castSucc_lt_last _).ne h).elim
    · exact Prod.ext (Fin.castSucc_injective m h2) (Fin.castSucc_injective m h1)
  have hdisj_tris : Disjoint oldTris newTris := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ht1
    obtain ⟨e, _, heq⟩ := Finset.mem_image.mp ht2
    have hdir := congrArg triDirEdges heq
    dsimp [newTri] at hdir; rw [triDirEdges_mkTri] at hdir
    have hmem : (e.1.castSucc, Fin.last m) ∈ triDirEdges (liftT a) := by
      rw [← hdir]; simp
    dsimp [liftT, triDirEdges] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> exact (Fin.castSucc_lt_last _).ne' h
  have hdir_eq : ∀ d : Fin (m + 1) × Fin (m + 1), d ∈ dirEdgesOf tris' ↔
      (∃ p ∈ dirEdgesOf D.tris, d = (p.1.castSucc, p.2.castSucc)) ∨
      (∃ e ∈ visEdges, d = (e.1.castSucc, Fin.last m) ∨
        d = (Fin.last m, e.2.castSucc) ∨ d = (e.2.castSucc, e.1.castSucc)) := by
    intro d
    constructor
    · intro hd
      obtain ⟨_, ht, hdt⟩ := Finset.mem_biUnion.mp hd
      rcases Finset.mem_union.mp ht with h1 | h2
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1
        left
        dsimp [liftT, triDirEdges] at hdt; simp only [Finset.mem_insert, Finset.mem_singleton] at hdt
        rcases hdt with rfl | rfl | rfl
        · exact ⟨(a.1, a.2.1), Finset.mem_biUnion.mpr ⟨a, ha, by dsimp [triDirEdges]; simp⟩, rfl⟩
        · exact ⟨(a.2.1, a.2.2), Finset.mem_biUnion.mpr ⟨a, ha, by dsimp [triDirEdges]; simp⟩, rfl⟩
        · exact ⟨(a.2.2, a.1), Finset.mem_biUnion.mpr ⟨a, ha, by dsimp [triDirEdges]; simp⟩, rfl⟩
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h2
        right; dsimp [newTri] at hdt; rw [triDirEdges_mkTri] at hdt
        simp only [Finset.mem_insert, Finset.mem_singleton] at hdt
        exact ⟨e, he, hdt⟩
    · rintro (⟨p, hp, rfl⟩ | ⟨e, he, hd⟩)
      · obtain ⟨a, ha, hpa⟩ := Finset.mem_biUnion.mp hp
        refine Finset.mem_biUnion.mpr ⟨liftT a, Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha), ?_⟩
        dsimp [liftT, triDirEdges] at hpa ⊢; simp only [Finset.mem_insert, Finset.mem_singleton] at hpa ⊢
        rcases hpa with h | h | h <;> rw [h] <;> simp
      · refine Finset.mem_biUnion.mpr ⟨newTri e, Finset.mem_union_right _ (Finset.mem_image_of_mem _ he), ?_⟩
        dsimp [newTri]; rw [triDirEdges_mkTri]
        simp only [Finset.mem_insert, Finset.mem_singleton]; exact hd
  have hedges_eq : edgesOf tris' =
      (edgesOf D.tris).image (fun p => (p.1.castSucc, p.2.castSucc)) ∪
      visVerts.image (fun v => mkEdge v.castSucc (Fin.last m)) := by
    ext d
    constructor
    · intro hd
      obtain ⟨_, ht, hdt⟩ := Finset.mem_biUnion.mp hd
      rcases Finset.mem_union.mp ht with h1 | h2
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1
        refine Finset.mem_union_left _ (Finset.mem_image.mpr ?_)
        dsimp [liftT, triEdges] at hdt; simp only [Finset.mem_insert, Finset.mem_singleton] at hdt
        rcases hdt with rfl | rfl | rfl
        · exact ⟨mkEdge a.1 a.2.1, Finset.mem_biUnion.mpr ⟨a, ha, by dsimp [triEdges]; simp⟩, (mkEdge_castSucc _ _).symm⟩
        · exact ⟨mkEdge a.2.1 a.2.2, Finset.mem_biUnion.mpr ⟨a, ha, by dsimp [triEdges]; simp⟩, (mkEdge_castSucc _ _).symm⟩
        · exact ⟨mkEdge a.2.2 a.1, Finset.mem_biUnion.mpr ⟨a, ha, by dsimp [triEdges]; simp⟩, (mkEdge_castSucc _ _).symm⟩
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h2
        dsimp [newTri] at hdt; rw [triEdges_mkTri] at hdt
        simp only [Finset.mem_insert, Finset.mem_singleton] at hdt
        rcases hdt with rfl | rfl | rfl
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨e.1, Finset.mem_union_left _ (Finset.mem_image_of_mem _ he), rfl⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨e.2, Finset.mem_union_right _ (Finset.mem_image_of_mem _ he), mkEdge_symm _ _⟩)
        · refine Finset.mem_union_left _ (Finset.mem_image.mpr ?_)
          have hmem : e ∈ dirEdgesOf D.tris := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
          obtain ⟨a, ha, hea⟩ := Finset.mem_biUnion.mp hmem
          refine ⟨mkEdge e.1 e.2, Finset.mem_biUnion.mpr ⟨a, ha, ?_⟩, by rw [← mkEdge_castSucc, mkEdge_symm]⟩
          dsimp [triDirEdges] at hea; simp only [Finset.mem_insert, Finset.mem_singleton] at hea
          dsimp [triEdges]; rcases hea with h | h | h <;> rw [h] <;> simp
    · intro hd
      rcases Finset.mem_union.mp hd with h1 | h2
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨a, ha, hpa⟩ := Finset.mem_biUnion.mp hp
        refine Finset.mem_biUnion.mpr ⟨liftT a, Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha), ?_⟩
        dsimp [liftT, triEdges] at hpa ⊢; simp only [Finset.mem_insert, Finset.mem_singleton] at hpa ⊢
        rcases hpa with rfl | rfl | rfl <;> simp [mkEdge_castSucc]
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h2
        rcases Finset.mem_union.mp hv with h1 | h2
        · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h1
          refine Finset.mem_biUnion.mpr ⟨newTri e, Finset.mem_union_right _ (Finset.mem_image_of_mem _ he), ?_⟩
          dsimp [newTri]; rw [triEdges_mkTri]; simp
        · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h2
          refine Finset.mem_biUnion.mpr ⟨newTri e, Finset.mem_union_right _ (Finset.mem_image_of_mem _ he), ?_⟩
          dsimp [newTri]; rw [triEdges_mkTri, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
          right; left; exact mkEdge_symm _ _
  have hhull_eq : ∀ d : Fin (m + 1) × Fin (m + 1), d ∈ hullDirEdges tris' ↔
      (∃ p ∈ hullDirEdges D.tris, p ∉ visEdges ∧ d = (p.1.castSucc, p.2.castSucc)) ∨
      d = (v_min.castSucc, Fin.last m) ∨ d = (Fin.last m, v_max.castSucc) := by
    intro d
    rw [hullDirEdges, Finset.mem_filter, hdir_eq, hdir_eq]
    constructor
    · rintro ⟨(⟨p, hp, rfl⟩ | ⟨e, he, rfl | rfl | rfl⟩), hnot⟩
      · left
        have hp_hull : p ∈ hullDirEdges D.tris := Finset.mem_filter.mpr
          ⟨hp, fun hopp => hnot (Or.inl ⟨(p.2, p.1), hopp, rfl⟩)⟩
        have hp_nvis : p ∉ visEdges := fun hvis =>
          hnot (Or.inr ⟨p, hvis, Or.inr (Or.inr rfl)⟩)
        exact ⟨p, hp_hull, hp_nvis, rfl⟩
      · by_cases h1 : e.1 = v_min
        · right; left; rw [h1]
        · exfalso
          obtain ⟨u, hu⟩ := huniq_src e.1 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)) h1
          exact hnot (Or.inr ⟨(u, e.1), hu, Or.inr (Or.inl rfl)⟩)
      · by_cases h2 : e.2 = v_max
        · right; right; rw [h2]
        · exfalso
          obtain ⟨u, hu⟩ := huniq_snk e.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)) h2
          exact hnot (Or.inr ⟨(e.2, u), hu, Or.inl rfl⟩)
      · exfalso
        exact hnot (Or.inl ⟨e, (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1, rfl⟩)
    · rintro (⟨p, hp, hnv, rfl⟩ | rfl | rfl)
      · refine ⟨Or.inl ⟨p, (Finset.mem_filter.mp hp).1, rfl⟩, ?_⟩
        rintro (⟨p', hp', heq⟩ | ⟨e, he, heq | heq | heq⟩)
        · have : p' = (p.2, p.1) := Prod.ext (Fin.castSucc_injective m (Prod.mk.inj heq).1).symm
            (Fin.castSucc_injective m (Prod.mk.inj heq).2).symm
          exact (Finset.mem_filter.mp hp).2 (this ▸ hp')
        · exact (Fin.castSucc_lt_last _).ne (Prod.mk.inj heq).2
        · exact (Fin.castSucc_lt_last _).ne (Prod.mk.inj heq).1
        · have : e = p := Prod.ext (Fin.castSucc_injective m (Prod.mk.inj heq).2).symm
            (Fin.castSucc_injective m (Prod.mk.inj heq).1).symm
          exact hnv (this ▸ he)
      · obtain ⟨u, hu⟩ := huniq_snk v_min hv_min hv_ne
        refine ⟨Or.inr ⟨(v_min, u), hu, Or.inl rfl⟩, ?_⟩
        rintro (⟨p, _, heq⟩ | ⟨e, he, heq | heq | heq⟩)
        · exact (Fin.castSucc_lt_last _).ne' (Prod.mk.inj heq).1
        · exact (Fin.castSucc_lt_last _).ne' (Prod.mk.inj heq).1
        · exact (hno_minmax e he).1 (Fin.castSucc_injective m (Prod.mk.inj heq).2).symm
        · exact (Fin.castSucc_lt_last _).ne' (Prod.mk.inj heq).1
      · obtain ⟨u, hu⟩ := huniq_src v_max hv_max hv_ne.symm
        refine ⟨Or.inr ⟨(u, v_max), hu, Or.inr (Or.inl rfl)⟩, ?_⟩
        rintro (⟨p, _, heq⟩ | ⟨e, he, heq | heq | heq⟩)
        · exact (Fin.castSucc_lt_last _).ne' (Prod.mk.inj heq).2
        · exact (hno_minmax e he).2 (Fin.castSucc_injective m (Prod.mk.inj heq).1).symm
        · exact (Fin.castSucc_lt_last _).ne' (Prod.mk.inj heq).2
        · exact (Fin.castSucc_lt_last _).ne' (Prod.mk.inj heq).2
  refine ⟨tris', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- canon
    intro t ht
    rcases Finset.mem_union.mp ht with h1 | h2
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1
      have hcan := D.canon a ha
      exact ⟨Fin.castSucc_lt_castSucc_iff.mpr hcan.1, Fin.castSucc_lt_castSucc_iff.mpr hcan.2.1, hcan.2.2⟩
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h2
      apply mkTri_canon
      have hneg := (Finset.mem_filter.mp he).2
      change 0 < orient (Q0 e.1) q (Q0 e.2)
      rw [orient_swap]; linarith
  · -- cover
    intro x ⟨c, hc0, hc1, hcx, hcy⟩
    let cq := c (Fin.last m)
    have hcq0 : 0 ≤ cq := hc0 (Fin.last m)
    have hsum_m : ∑ i : Fin m, c i.castSucc = 1 - cq := by
      have := Fin.sum_univ_castSucc c; linarith
    have hcq1 : cq ≤ 1 := by
      have : 0 ≤ ∑ i : Fin m, c i.castSucc := Finset.sum_nonneg fun i _ => hc0 i.castSucc
      linarith
    by_cases hc_eq1 : cq = 1
    · obtain ⟨e, he⟩ := hvis_ne
      have hothers : ∀ i : Fin m, c i.castSucc = 0 := fun i => by
        have := Finset.single_le_sum (fun j _ => hc0 j.castSucc) (Finset.mem_univ i)
        linarith [hc0 i.castSucc, hsum_m, hc_eq1]
      have h1' : c (Fin.last m) = 1 := hc_eq1
      have hx_eq : x = q := Prod.ext
        (by rw [← hcx, Fin.sum_univ_castSucc]; simp [hothers, q, h1'])
        (by rw [← hcy, Fin.sum_univ_castSucc]; simp [hothers, q, h1'])
      refine ⟨newTri e, Finset.mem_union_right _ (Finset.mem_image_of_mem _ he), ?_⟩
      rw [hx_eq]; dsimp [newTri]; rw [triClosed_mkTri]
      have hneg := (Finset.mem_filter.mp he).2
      refine ⟨by rw [orient_self_left], ?_, by rw [orient_self_right]⟩
      change 0 ≤ orient (Q0 e.1) q (Q0 e.2)
      rw [orient_swap]; linarith
    · have hden : 0 < 1 - cq := lt_of_le_of_ne (by linarith) (fun h => hc_eq1 (by linarith))
      let y : ℝ × ℝ := ((∑ i : Fin m, c i.castSucc * (Q0 i).1) / (1 - cq),
                        (∑ i : Fin m, c i.castSucc * (Q0 i).2) / (1 - cq))
      have hy_conv : inConv Q0 y := by
        refine ⟨fun i => c i.castSucc / (1 - cq), fun i => div_nonneg (hc0 i.castSucc) hden.le,
          by rw [← Finset.sum_div, hsum_m, div_self hden.ne'], ?_, ?_⟩
        · dsimp [y]; simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
        · dsimp [y]; simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
      have hx_comb : x = ((1 - cq) * y.1 + cq * q.1, (1 - cq) * y.2 + cq * q.2) := by
        apply Prod.ext
        · rw [← hcx, Fin.sum_univ_castSucc]; dsimp [y, Q0, q, cq]
          rw [mul_div_cancel₀ _ hden.ne']
        · rw [← hcy, Fin.sum_univ_castSucc]; dsimp [y, Q0, q, cq]
          rw [mul_div_cancel₀ _ hden.ne']
      have hwy : 0 < (q.1 - y.1) * w.1 + (q.2 - y.2) * w.2 := by
        obtain ⟨cy, hcy0, hcy1, hcyx, hcyy⟩ := hy_conv
        have hex : ∃ i : Fin m, 0 < cy i := by
          by_contra hall; push Not at hall
          have h0 : ∑ i : Fin m, cy i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (hall i) (hcy0 i)
          linarith
        obtain ⟨i₀, hi₀⟩ := hex
        have hid : (q.1 - y.1) * w.1 + (q.2 - y.2) * w.2 =
            ∑ i : Fin m, cy i * ((q.1 - (Q0 i).1) * w.1 + (q.2 - (Q0 i).2) * w.2) := by
          have hx1 : q.1 - y.1 = ∑ i : Fin m, cy i * (q.1 - (Q0 i).1) := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hcy1, one_mul, hcyx]
          have hy1 : q.2 - y.2 = ∑ i : Fin m, cy i * (q.2 - (Q0 i).2) := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hcy1, one_mul, hcyy]
          rw [hx1, hy1, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [hid]
        exact lt_of_lt_of_le (mul_pos hi₀ (hw_pos i₀))
          (Finset.single_le_sum (fun i _ => mul_nonneg (hcy0 i) (hw_pos i).le) (Finset.mem_univ i₀))
      have hwx : 0 < (q.1 - x.1) * w.1 + (q.2 - x.2) * w.2 := by
        have : (q.1 - x.1) * w.1 + (q.2 - x.2) * w.2 =
            (1 - cq) * ((q.1 - y.1) * w.1 + (q.2 - y.2) * w.2) := by
          rw [hx_comb]; dsimp; ring
        rw [this]; exact mul_pos hden hwy
      have hmin_x : 0 ≤ orient (Q0 v_min) q x := by
        rw [hx_comb, orient_convex_right, orient_self_right, mul_zero, add_zero]
        exact mul_nonneg hden.le (orient_nonneg_of_inConv hmin_bd hy_conv)
      have hmax_x : 0 ≤ orient q (Q0 v_max) x := by
        rw [hx_comb, orient_convex_right, orient_self_outer, mul_zero, add_zero]
        exact mul_nonneg hden.le (orient_nonneg_of_inConv hmax_bd hy_conv)
      obtain ⟨e, he, he1_x, he2_x⟩ := hwedge x hwx hmin_x hmax_x
      have hα : 0 ≤ orient (Q0 e.1) (Q0 e.2) y :=
        orient_nonneg_of_inConv (D.hull_bd e (Finset.mem_filter.mp he).1) hy_conv
      have hβ : 0 < -orient (Q0 e.1) (Q0 e.2) q := neg_pos.mpr (Finset.mem_filter.mp he).2
      set α := orient (Q0 e.1) (Q0 e.2) y
      set β := -orient (Q0 e.1) (Q0 e.2) q
      have hab : 0 < α + β := by linarith
      let sP := α / (α + β)
      by_cases hcs : sP ≤ cq
      · refine ⟨newTri e, Finset.mem_union_right _ (Finset.mem_image_of_mem _ he), ?_⟩
        dsimp [newTri]; rw [triClosed_mkTri]
        have horx : orient (Q0 e.1) (Q0 e.2) x = (1 - cq) * α - cq * β := by
          rw [hx_comb, orient_convex_right]; dsimp [α, β]; ring
        have hle0 : (1 - cq) * α - cq * β ≤ 0 := by
          have : α ≤ cq * (α + β) := (div_le_iff₀ hab).mp hcs
          linarith
        refine ⟨?_, ?_, he1_x⟩
        · change 0 ≤ orient x q (Q0 e.2); dsimp [orient] at *; linarith [he2_x]
        · change 0 ≤ orient (Q0 e.1) x (Q0 e.2); dsimp [orient] at *; linarith [horx, hle0]
      · push Not at hcs
        have hsP_pos : 0 < sP := lt_of_le_of_lt hcq0 hcs
        let P : ℝ × ℝ := ((1 - sP) * y.1 + sP * q.1, (1 - sP) * y.2 + sP * q.2)
        have hP_0 : orient (Q0 e.1) (Q0 e.2) P = 0 := by
          dsimp [P]; rw [orient_convex_right]
          have hy_a : orient (Q0 e.1) (Q0 e.2) y = α := rfl
          have hq_b : orient (Q0 e.1) (Q0 e.2) q = -β := by dsimp [β]; ring
          rw [hy_a, hq_b]; dsimp [sP]; field_simp [hab.ne']; ring
        have hP_1 : 0 ≤ orient (Q0 e.1) q P := by
          have hx1 : orient (Q0 e.1) q x = (1 - cq) * orient (Q0 e.1) q y := by
            rw [hx_comb, orient_convex_right, orient_self_right, mul_zero, add_zero]
          have hy1 : 0 ≤ orient (Q0 e.1) q y := by nlinarith only [hx1, hden, he1_x]
          dsimp [P]; rw [orient_convex_right, orient_self_right, mul_zero, add_zero]
          have h1sP : 0 < 1 - sP := by dsimp [sP]; rw [sub_pos, div_lt_one hab]; linarith
          exact mul_nonneg h1sP.le hy1
        have hP_2 : 0 ≤ orient q (Q0 e.2) P := by
          have hx2 : orient q (Q0 e.2) x = (1 - cq) * orient q (Q0 e.2) y := by
            rw [hx_comb, orient_convex_right, orient_self_outer, mul_zero, add_zero]
          have hy2 : 0 ≤ orient q (Q0 e.2) y := by nlinarith only [hx2, hden, he2_x]
          dsimp [P]; rw [orient_convex_right, orient_self_outer, mul_zero, add_zero]
          have h1sP : 0 < 1 - sP := by dsimp [sP]; rw [sub_pos, div_lt_one hab]; linarith
          exact mul_nonneg h1sP.le hy2
        have hP_conv : inConv Q0 P := by
          have hcram := orient_cramer (Q0 e.1) (Q0 e.2) q P
          have hsum := orient_bary_sum (Q0 e.1) (Q0 e.2) q P
          let lam : ℝ := orient (Q0 e.1) q P / β
          have hlam0 : 0 ≤ lam := div_nonneg hP_1 hβ.le
          have h1sub : 1 - lam = orient q (Q0 e.2) P / β := by
            dsimp [lam]; rw [one_sub_div hβ.ne']
            congr 1; dsimp [β, orient] at *; linarith [hsum, hP_0]
          have hlam1 : lam ≤ 1 := by
            have : 0 ≤ 1 - lam := h1sub ▸ div_nonneg hP_2 hβ.le
            linarith
          have hP_seg : P = ((1 - lam) * (Q0 e.1).1 + lam * (Q0 e.2).1,
                             (1 - lam) * (Q0 e.1).2 + lam * (Q0 e.2).2) := by
            rw [h1sub]; dsimp [lam]
            have h1 : orient P (Q0 e.2) q = -orient q (Q0 e.2) P := by dsimp [orient]; ring
            have h2 : orient (Q0 e.1) P q = -orient (Q0 e.1) q P := by dsimp [orient]; ring
            have hc1 := hcram.1; have hc2 := hcram.2
            rw [h1, h2, hP_0, zero_mul, add_zero] at hc1 hc2
            apply Prod.ext
            · field_simp [hβ.ne']; dsimp [β] at *; linarith
            · field_simp [hβ.ne']; dsimp [β] at *; linarith
          rw [hP_seg]
          exact inConv_convex (mem_inConv_pt Q0 e.1) (mem_inConv_pt Q0 e.2) hlam0 hlam1
        have hx_conv : inConv Q0 x := by
          have hrat0 : 0 ≤ cq / sP := div_nonneg hcq0 hsP_pos.le
          have hrat1 : cq / sP ≤ 1 := (div_le_one hsP_pos).mpr hcs.le
          have hx_eq : x = ((1 - cq / sP) * y.1 + (cq / sP) * P.1,
                            (1 - cq / sP) * y.2 + (cq / sP) * P.2) := by
            rw [hx_comb]; dsimp [P]; apply Prod.ext <;> (field_simp [hsP_pos.ne']; ring)
          rw [hx_eq]
          exact inConv_convex hy_conv hP_conv hrat0 hrat1
        obtain ⟨a, ha, hxa⟩ := D.cover x hx_conv
        exact ⟨liftT a, Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha), hxa⟩
  · -- disjoint_open
    intro t₁ ht₁ t₂ ht₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_union.mp ht₁ with h1 | h1 <;> rcases Finset.mem_union.mp ht₂ with h2 | h2
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h2
      have hab : a ≠ b := fun h => hne (by rw [h])
      exact Set.disjoint_left.mp (D.disjoint_open a ha b hb hab) hx₁ hx₂
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h2
      have hxa : inConv Q0 x := triClosed_subset_inConv (D.canon a ha).2.2
        (triClosed_iff_edges.mpr (by have := triOpen_iff_edges.mp hx₁; exact ⟨this.1.le, this.2.1.le, this.2.2.le⟩))
      have hge := orient_nonneg_of_inConv (D.hull_bd e (Finset.mem_filter.mp he).1) hxa
      dsimp [newTri] at hx₂; rw [triOpen_mkTri] at hx₂
      have hlt : 0 < orient (Q0 e.1) x (Q0 e.2) := hx₂.2.1
      have hswap : orient (Q0 e.1) x (Q0 e.2) = -orient (Q0 e.1) (Q0 e.2) x := by dsimp [orient]; ring
      linarith
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h2
      have hxa : inConv Q0 x := triClosed_subset_inConv (D.canon a ha).2.2
        (triClosed_iff_edges.mpr (by have := triOpen_iff_edges.mp hx₂; exact ⟨this.1.le, this.2.1.le, this.2.2.le⟩))
      have hge := orient_nonneg_of_inConv (D.hull_bd e (Finset.mem_filter.mp he).1) hxa
      dsimp [newTri] at hx₁; rw [triOpen_mkTri] at hx₁
      have hlt : 0 < orient (Q0 e.1) x (Q0 e.2) := hx₁.2.1
      have hswap : orient (Q0 e.1) x (Q0 e.2) = -orient (Q0 e.1) (Q0 e.2) x := by dsimp [orient]; ring
      linarith
    · obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.mp h2
      have hene : e₁ ≠ e₂ := fun h => hne (by rw [h])
      dsimp [newTri] at hx₁ hx₂; rw [triOpen_mkTri] at hx₁ hx₂
      have hwx : 0 < (q.1 - x.1) * w.1 + (q.2 - x.2) * w.2 := by
        have hpos1 : 0 < orient (Q0 e₁.1) q (Q0 e₁.2) := by
          have := (Finset.mem_filter.mp he₁).2; rw [orient_swap]; linarith
        have hsum := orient_bary_sum (Q0 e₁.1) q (Q0 e₁.2) x
        have hcram := orient_cramer (Q0 e₁.1) q (Q0 e₁.2) x
        have ha : 0 < orient x q (Q0 e₁.2) := hx₁.1
        have hb : 0 < orient (Q0 e₁.1) x (Q0 e₁.2) := hx₁.2.1
        have hc : 0 < orient (Q0 e₁.1) q x := hx₁.2.2
        have hid : orient (Q0 e₁.1) q (Q0 e₁.2) * ((q.1 - x.1) * w.1 + (q.2 - x.2) * w.2) =
            orient x q (Q0 e₁.2) * ((q.1 - (Q0 e₁.1).1) * w.1 + (q.2 - (Q0 e₁.1).2) * w.2) +
            orient (Q0 e₁.1) q x * ((q.1 - (Q0 e₁.2).1) * w.1 + (q.2 - (Q0 e₁.2).2) * w.2) := by
          have h1 : orient (Q0 e₁.1) q (Q0 e₁.2) * (q.1 - x.1) =
              orient x q (Q0 e₁.2) * (q.1 - (Q0 e₁.1).1) + orient (Q0 e₁.1) q x * (q.1 - (Q0 e₁.2).1) := by
            linear_combination -q.1 * hsum - hcram.1
          have h2 : orient (Q0 e₁.1) q (Q0 e₁.2) * (q.2 - x.2) =
              orient x q (Q0 e₁.2) * (q.2 - (Q0 e₁.1).2) + orient (Q0 e₁.1) q x * (q.2 - (Q0 e₁.2).2) := by
            linear_combination -q.2 * hsum - hcram.2
          linear_combination w.1 * h1 + w.2 * h2
        have hrhs : 0 < orient x q (Q0 e₁.2) * ((q.1 - (Q0 e₁.1).1) * w.1 + (q.2 - (Q0 e₁.1).2) * w.2) +
            orient (Q0 e₁.1) q x * ((q.1 - (Q0 e₁.2).1) * w.1 + (q.2 - (Q0 e₁.2).2) * w.2) :=
          add_pos (mul_pos ha (hw_pos e₁.1)) (mul_pos hc (hw_pos e₁.2))
        nlinarith only [hid, hpos1, hrhs]
      have hs1_lo : slope q w (Q0 e₁.1) < slope q w x :=
        (slope_lt_iff_orient hw (hw_pos e₁.1) hwx).mpr (by dsimp [orient] at *; linarith [hx₁.2.2])
      have hs1_hi : slope q w x < slope q w (Q0 e₁.2) :=
        (slope_lt_iff_orient hw hwx (hw_pos e₁.2)).mpr (by dsimp [orient] at *; linarith [hx₁.1])
      have hs2_lo : slope q w (Q0 e₂.1) < slope q w x :=
        (slope_lt_iff_orient hw (hw_pos e₂.1) hwx).mpr (by dsimp [orient] at *; linarith [hx₂.2.2])
      have hs2_hi : slope q w x < slope q w (Q0 e₂.2) :=
        (slope_lt_iff_orient hw hwx (hw_pos e₂.2)).mpr (by dsimp [orient] at *; linarith [hx₂.1])
      rcases hdisj_slope e₁ he₁ e₂ he₂ hene with hle | hle <;> linarith
  · -- no_interior_pt
    intro t ht v hv
    rcases Finset.mem_union.mp ht with h1 | h2
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1
      by_cases hvl : v = Fin.last m
      · exfalso; rw [hvl] at hv
        exact hq_not_conv (triClosed_subset_inConv (D.canon a ha).2.2 hv)
      · let i : Fin m := ⟨v.val, by have := v.isLt; have : v.val ≠ m := fun h => hvl (Fin.ext h); omega⟩
        have hveq : v = i.castSucc := Fin.ext rfl
        rw [hveq] at hv ⊢
        rcases D.no_interior_pt a ha i hv with h | h | h <;> simp [liftT, h]
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h2
      by_cases hvl : v = Fin.last m
      · subst hvl; exact mkTri_mem_verts (Or.inr (Or.inl rfl))
      · let i : Fin m := ⟨v.val, by have := v.isLt; have : v.val ≠ m := fun h => hvl (Fin.ext h); omega⟩
        have hveq : v = i.castSucc := Fin.ext rfl
        rw [hveq] at hv ⊢
        dsimp [newTri] at hv; rw [triClosed_mkTri] at hv
        have hbd := D.hull_bd e (Finset.mem_filter.mp he).1 i
        have hswap : orient (Q0 e.1) (Q0 i) (Q0 e.2) = -orient (Q0 e.1) (Q0 e.2) (Q0 i) := by
          dsimp [orient]; ring
        have hor0 : orient (Q0 e.1) (Q0 e.2) (Q0 i) = 0 := by
          have : 0 ≤ orient (Q0 e.1) (Q0 i) (Q0 e.2) := hv.2.1
          linarith
        have hβ : 0 < -orient (Q0 e.1) (Q0 e.2) q := neg_pos.mpr (Finset.mem_filter.mp he).2
        have hsum := orient_bary_sum (Q0 e.1) (Q0 e.2) q (Q0 i)
        have hcram := orient_cramer (Q0 e.1) (Q0 e.2) q (Q0 i)
        let lam : ℝ := orient (Q0 e.1) q (Q0 i) / (-orient (Q0 e.1) (Q0 e.2) q)
        have hlam0 : 0 ≤ lam := div_nonneg hv.2.2 hβ.le
        have hq2i : 0 ≤ orient q (Q0 e.2) (Q0 i) := by
          have : orient q (Q0 e.2) (Q0 i) = orient (Q0 i) q (Q0 e.2) := by dsimp [orient]; ring
          linarith [hv.1]
        have h1sub : 1 - lam = orient q (Q0 e.2) (Q0 i) / (-orient (Q0 e.1) (Q0 e.2) q) := by
          dsimp [lam]; rw [one_sub_div hβ.ne']; congr 1
          dsimp [orient] at *; linarith [hsum, hor0]
        have hlam1 : lam ≤ 1 := by
          have : 0 ≤ 1 - lam := h1sub ▸ div_nonneg hq2i hβ.le
          linarith
        have hQi_seg : Q0 i = ((1 - lam) * (Q0 e.1).1 + lam * (Q0 e.2).1,
                               (1 - lam) * (Q0 e.1).2 + lam * (Q0 e.2).2) := by
          rw [h1sub]; dsimp [lam]
          have h1 : orient (Q0 i) (Q0 e.2) q = -orient q (Q0 e.2) (Q0 i) := by dsimp [orient]; ring
          have h2 : orient (Q0 e.1) (Q0 i) q = -orient (Q0 e.1) q (Q0 i) := by dsimp [orient]; ring
          have hc1 := hcram.1; have hc2 := hcram.2
          rw [h1, h2, hor0, zero_mul, add_zero] at hc1 hc2
          apply Prod.ext
          · dsimp; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hβ.ne']; linarith
          · dsimp; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hβ.ne']; linarith
        have hmem_dir : e ∈ dirEdgesOf D.tris := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
        obtain ⟨a, ha, hea⟩ := Finset.mem_biUnion.mp hmem_dir
        have hcan := D.canon a ha
        have ha_v : Q0 a.1 ∈ triClosed Q0 a ∧ Q0 a.2.1 ∈ triClosed Q0 a ∧ Q0 a.2.2 ∈ triClosed Q0 a :=
          ⟨triClosed_iff_edges.mpr ⟨by rw [orient_self_outer], by rw [← orient_cyc]; exact hcan.2.2.le, by rw [orient_self_right]⟩,
           triClosed_iff_edges.mpr ⟨by rw [orient_self_right], by rw [orient_self_outer], by rw [orient_cyc]; exact hcan.2.2.le⟩,
           triClosed_iff_edges.mpr ⟨hcan.2.2.le, by rw [orient_self_right], by rw [orient_self_outer]⟩⟩
        have hv1 : Q0 e.1 ∈ triClosed Q0 a := by
          dsimp [triDirEdges] at hea; simp only [Finset.mem_insert, Finset.mem_singleton] at hea
          rcases hea with h | h | h <;> rw [h]
          · exact ha_v.1
          · exact ha_v.2.1
          · exact ha_v.2.2
        have hv2 : Q0 e.2 ∈ triClosed Q0 a := by
          dsimp [triDirEdges] at hea; simp only [Finset.mem_insert, Finset.mem_singleton] at hea
          rcases hea with h | h | h <;> rw [h]
          · exact ha_v.2.1
          · exact ha_v.2.2
          · exact ha_v.1
        have hQi_in_a : Q0 i ∈ triClosed Q0 a := by
          rw [hQi_seg, triClosed_iff_edges]; rw [triClosed_iff_edges] at hv1 hv2
          refine ⟨by rw [orient_convex_right]; exact add_nonneg (mul_nonneg (by linarith) hv1.1) (mul_nonneg hlam0 hv2.1),
                  by rw [orient_convex_right]; exact add_nonneg (mul_nonneg (by linarith) hv1.2.1) (mul_nonneg hlam0 hv2.2.1),
                  by rw [orient_convex_right]; exact add_nonneg (mul_nonneg (by linarith) hv1.2.2) (mul_nonneg hlam0 hv2.2.2)⟩
        have hverts : i = e.1 ∨ i = e.2 := by
          have hv_a := D.no_interior_pt a ha i hQi_in_a
          dsimp [triDirEdges] at hea; simp only [Finset.mem_insert, Finset.mem_singleton] at hea
          rcases hea with h | h | h <;> rcases hv_a with hv | hv | hv
          · left; rw [hv, (Prod.mk.inj h).1]
          · right; rw [hv, (Prod.mk.inj h).2]
          · exfalso; rw [hv, (Prod.mk.inj h).1, (Prod.mk.inj h).2] at hor0; linarith [hcan.2.2]
          · exfalso; rw [hv, (Prod.mk.inj h).1, (Prod.mk.inj h).2] at hor0
            have : orient (Q0 a.2.1) (Q0 a.2.2) (Q0 a.1) = orient (Q0 a.1) (Q0 a.2.1) (Q0 a.2.2) := by dsimp [orient]; ring
            linarith [hcan.2.2]
          · left; rw [hv, (Prod.mk.inj h).1]
          · right; rw [hv, (Prod.mk.inj h).2]
          · right; rw [hv, (Prod.mk.inj h).2]
          · exfalso; rw [hv, (Prod.mk.inj h).1, (Prod.mk.inj h).2] at hor0
            have : orient (Q0 a.2.2) (Q0 a.1) (Q0 a.2.1) = orient (Q0 a.1) (Q0 a.2.1) (Q0 a.2.2) := by dsimp [orient]; ring
            linarith [hcan.2.2]
          · left; rw [hv, (Prod.mk.inj h).1]
        apply mkTri_mem_verts
        rcases hverts with h | h
        · left; exact congrArg Fin.castSucc h
        · right; right; exact congrArg Fin.castSucc h
  · -- edge_unique
    intro d t₁ ht₁ t₂ ht₂ hd₁ hd₂
    rcases Finset.mem_union.mp ht₁ with h1 | h1 <;> rcases Finset.mem_union.mp ht₂ with h2 | h2
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h2
      dsimp [liftT, triDirEdges] at hd₁ hd₂
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd₁ hd₂
      have hd_eq : ∃ p : Fin m × Fin m, d = (p.1.castSucc, p.2.castSucc) ∧
          p ∈ triDirEdges a ∧ p ∈ triDirEdges b := by
        rcases hd₁ with rfl | rfl | rfl <;> rcases hd₂ with h | h | h <;>
          simp only [Prod.mk.injEq] at h
        all_goals first
          | exact ⟨(a.1, a.2.1), rfl, by dsimp [triDirEdges]; simp,
              by rw [Fin.castSucc_injective m h.1, Fin.castSucc_injective m h.2]; dsimp [triDirEdges]; simp⟩
          | exact ⟨(a.2.1, a.2.2), rfl, by dsimp [triDirEdges]; simp,
              by rw [Fin.castSucc_injective m h.1, Fin.castSucc_injective m h.2]; dsimp [triDirEdges]; simp⟩
          | exact ⟨(a.2.2, a.1), rfl, by dsimp [triDirEdges]; simp,
              by rw [Fin.castSucc_injective m h.1, Fin.castSucc_injective m h.2]; dsimp [triDirEdges]; simp⟩
      obtain ⟨p, _, hpa, hpb⟩ := hd_eq
      rw [D.edge_unique p a ha b hb hpa hpb]
    · exfalso
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h2
      dsimp [newTri] at hd₂; rw [triDirEdges_mkTri] at hd₂
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd₂
      dsimp [liftT, triDirEdges] at hd₁; simp only [Finset.mem_insert, Finset.mem_singleton] at hd₁
      rcases hd₂ with rfl | rfl | rfl
      · rcases hd₁ with h | h | h <;> exact (Fin.castSucc_lt_last _).ne (Prod.mk.inj h).2.symm
      · rcases hd₁ with h | h | h <;> exact (Fin.castSucc_lt_last _).ne (Prod.mk.inj h).1.symm
      · have he_opp : (e.2, e.1) ∈ dirEdgesOf D.tris := by
          refine Finset.mem_biUnion.mpr ⟨a, ha, ?_⟩
          rcases hd₁ with h | h | h
          · rw [Fin.castSucc_injective m (Prod.mk.inj h).1, Fin.castSucc_injective m (Prod.mk.inj h).2]
            dsimp [triDirEdges]; simp
          · rw [Fin.castSucc_injective m (Prod.mk.inj h).1, Fin.castSucc_injective m (Prod.mk.inj h).2]
            dsimp [triDirEdges]; simp
          · rw [Fin.castSucc_injective m (Prod.mk.inj h).1, Fin.castSucc_injective m (Prod.mk.inj h).2]
            dsimp [triDirEdges]; simp
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2 he_opp
    · exfalso
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h2
      dsimp [newTri] at hd₁; rw [triDirEdges_mkTri] at hd₁
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd₁
      dsimp [liftT, triDirEdges] at hd₂; simp only [Finset.mem_insert, Finset.mem_singleton] at hd₂
      rcases hd₁ with rfl | rfl | rfl
      · rcases hd₂ with h | h | h <;> exact (Fin.castSucc_lt_last _).ne (Prod.mk.inj h).2.symm
      · rcases hd₂ with h | h | h <;> exact (Fin.castSucc_lt_last _).ne (Prod.mk.inj h).1.symm
      · have he_opp : (e.2, e.1) ∈ dirEdgesOf D.tris := by
          refine Finset.mem_biUnion.mpr ⟨a, ha, ?_⟩
          rcases hd₂ with h | h | h
          · rw [Fin.castSucc_injective m (Prod.mk.inj h).1, Fin.castSucc_injective m (Prod.mk.inj h).2]
            dsimp [triDirEdges]; simp
          · rw [Fin.castSucc_injective m (Prod.mk.inj h).1, Fin.castSucc_injective m (Prod.mk.inj h).2]
            dsimp [triDirEdges]; simp
          · rw [Fin.castSucc_injective m (Prod.mk.inj h).1, Fin.castSucc_injective m (Prod.mk.inj h).2]
            dsimp [triDirEdges]; simp
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2 he_opp
    · obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.mp h2
      dsimp [newTri] at hd₁ hd₂; rw [triDirEdges_mkTri] at hd₁ hd₂
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd₁ hd₂
      have he_eq : e₁ = e₂ := by
        rcases hd₁ with rfl | rfl | rfl <;> rcases hd₂ with h | h | h
        · have h1 := Fin.castSucc_injective m (Prod.mk.inj h).1
          have hcard1 := D.hull_out e₁.1; rw [Finset.card_le_one] at hcard1
          exact hcard1 e₁ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he₁).1, rfl⟩)
            e₂ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he₂).1, h1.symm⟩)
        · exact ((Fin.castSucc_lt_last _).ne (Prod.mk.inj h).1).elim
        · exact ((Fin.castSucc_lt_last _).ne' (Prod.mk.inj h).2).elim
        · exact ((Fin.castSucc_lt_last _).ne' (Prod.mk.inj h).1).elim
        · have h2 := Fin.castSucc_injective m (Prod.mk.inj h).2
          have hcard1 := D.hull_in e₁.2; rw [Finset.card_le_one] at hcard1
          exact hcard1 e₁ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he₁).1, rfl⟩)
            e₂ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he₂).1, h2.symm⟩)
        · exact ((Fin.castSucc_lt_last _).ne' (Prod.mk.inj h).1).elim
        · exact ((Fin.castSucc_lt_last _).ne (Prod.mk.inj h).2).elim
        · exact ((Fin.castSucc_lt_last _).ne (Prod.mk.inj h).1).elim
        · exact Prod.ext (Fin.castSucc_injective m (Prod.mk.inj h).2)
            (Fin.castSucc_injective m (Prod.mk.inj h).1)
      rw [he_eq]
  · -- euler
    have hcard_tris : tris'.card = D.tris.card + visEdges.card := by
      dsimp [tris']; rw [Finset.card_union_of_disjoint hdisj_tris,
        Finset.card_image_of_injective _ hlift_inj, Finset.card_image_of_injOn hnew_inj]
    have hdisj_edges : Disjoint
        ((edgesOf D.tris).image (fun p => (p.1.castSucc, p.2.castSucc)))
        (visVerts.image (fun v => mkEdge v.castSucc (Fin.last m))) := by
      rw [Finset.disjoint_left]
      intro d h1 h2
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp h2
      have hmk : mkEdge v.castSucc (Fin.last m) = (v.castSucc, Fin.last m) := by
        dsimp [mkEdge]; simp [(Fin.castSucc_lt_last v).le]
      rw [hmk] at hv
      exact (Fin.castSucc_lt_last _).ne' (Prod.mk.inj hv).2
    have hcard_edges : (edgesOf tris').card = (edgesOf D.tris).card + visVerts.card := by
      rw [hedges_eq, Finset.card_union_of_disjoint hdisj_edges,
        Finset.card_image_of_injective _ (fun a b h => Prod.ext
          (Fin.castSucc_injective m (Prod.mk.inj h).1) (Fin.castSucc_injective m (Prod.mk.inj h).2)),
        Finset.card_image_of_injective _ (fun a b h => by
          rw [mkEdge_eq_iff] at h
          rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Fin.castSucc_injective m h1
          · exact ((Fin.castSucc_lt_last _).ne h1).elim)]
    have heul := D.euler
    change visVerts.card = visEdges.card + 1 at hcard_vis
    omega
  · -- dual_conn
    have hold_conn : ∀ a ∈ D.tris, ∀ b ∈ D.tris,
        Relation.ReflTransGen (dualAdj tris') (liftT a) (liftT b) := by
      intro a ha b hb
      have hpath := D.dual_conn a ha b hb
      clear ha hb
      induction hpath with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hadj ih =>
        obtain ⟨hx, hy, p, hp1, hp2⟩ := hadj
        refine Relation.ReflTransGen.tail ih
          ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx),
           Finset.mem_union_left _ (Finset.mem_image_of_mem _ hy),
           (p.1.castSucc, p.2.castSucc), ?_, ?_⟩
        · dsimp [liftT, triDirEdges] at hp1 ⊢; simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 ⊢
          rcases hp1 with h | h | h <;> rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2] <;> simp
        · dsimp [liftT, triDirEdges] at hp2 ⊢; simp only [Finset.mem_insert, Finset.mem_singleton] at hp2 ⊢
          rcases hp2 with h | h | h <;> rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2] <;> simp
    have hnew_to_old : ∀ e ∈ visEdges, ∃ a ∈ D.tris,
        dualAdj tris' (newTri e) (liftT a) ∧ dualAdj tris' (liftT a) (newTri e) := by
      intro e he
      have hmem : e ∈ dirEdgesOf D.tris := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
      obtain ⟨a, ha, hea⟩ := Finset.mem_biUnion.mp hmem
      have ha_dir : (e.1.castSucc, e.2.castSucc) ∈ triDirEdges (liftT a) := by
        dsimp [liftT, triDirEdges] at hea ⊢; simp only [Finset.mem_insert, Finset.mem_singleton] at hea ⊢
        rcases hea with h | h | h <;> rw [h] <;> simp
      have he_dir : (e.2.castSucc, e.1.castSucc) ∈ triDirEdges (newTri e) := by
        dsimp [newTri]; rw [triDirEdges_mkTri]; simp
      refine ⟨a, ha,
        ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ he),
         Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha),
         (e.2.castSucc, e.1.castSucc), he_dir, ha_dir⟩,
        ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha),
         Finset.mem_union_right _ (Finset.mem_image_of_mem _ he),
         (e.1.castSucc, e.2.castSucc), ha_dir, he_dir⟩⟩
    intro t₁ ht₁ t₂ ht₂
    rcases Finset.mem_union.mp ht₁ with h1 | h1 <;> rcases Finset.mem_union.mp ht₂ with h2 | h2
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h2
      exact hold_conn a ha b hb
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h2
      obtain ⟨b, hb, _, hba⟩ := hnew_to_old e he
      exact Relation.ReflTransGen.tail (hold_conn a ha b hb) hba
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h2
      obtain ⟨a, ha, hab, _⟩ := hnew_to_old e he
      exact Relation.ReflTransGen.head hab (hold_conn a ha b hb)
    · obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.mp h2
      obtain ⟨a, ha, h1a, _⟩ := hnew_to_old e₁ he₁
      obtain ⟨b, hb, _, hb2⟩ := hnew_to_old e₂ he₂
      exact Relation.ReflTransGen.head h1a (Relation.ReflTransGen.tail (hold_conn a ha b hb) hb2)
  · -- hull_bd
    intro d hd u
    rw [hhull_eq] at hd
    by_cases hul : u = Fin.last m
    · subst hul
      rcases hd with ⟨p, hp, hnv, rfl⟩ | rfl | rfl
      · by_contra hlt; push Not at hlt
        exact hnv (Finset.mem_filter.mpr ⟨hp, hlt⟩)
      · rw [orient_self_right]
      · rw [orient_self_outer]
    · let i : Fin m := ⟨u.val, by have := u.isLt; have : u.val ≠ m := fun h => hul (Fin.ext h); omega⟩
      have hueq : u = i.castSucc := Fin.ext rfl
      rw [hueq]
      rcases hd with ⟨p, hp, _, rfl⟩ | rfl | rfl
      · exact D.hull_bd p hp i
      · exact hmin_bd i
      · exact hmax_bd i
  · -- hull_out
    intro v; rw [Finset.card_le_one]
    intro d₁ hd₁ d₂ hd₂
    simp only [Finset.mem_filter, hhull_eq] at hd₁ hd₂
    rcases hd₁.1 with ⟨p₁, hp₁, hnv₁, rfl⟩ | rfl | rfl <;>
      rcases hd₂.1 with ⟨p₂, hp₂, hnv₂, rfl⟩ | rfl | rfl
    · have hp_eq : p₁.1 = p₂.1 := Fin.castSucc_injective m (hd₁.2.trans hd₂.2.symm)
      have hcard1 := D.hull_out p₁.1; rw [Finset.card_le_one] at hcard1
      have := hcard1 p₁ (Finset.mem_filter.mpr ⟨hp₁, rfl⟩) p₂ (Finset.mem_filter.mpr ⟨hp₂, hp_eq.symm⟩)
      rw [this]
    · exfalso
      have hp1_eq : p₁.1 = v_min := Fin.castSucc_injective m (hd₁.2.trans hd₂.2.symm)
      obtain ⟨u, hu⟩ := huniq_snk v_min hv_min hv_ne
      have hcard1 := D.hull_out v_min; rw [Finset.card_le_one] at hcard1
      have := hcard1 p₁ (Finset.mem_filter.mpr ⟨hp₁, hp1_eq⟩) (v_min, u)
        (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, rfl⟩)
      exact hnv₁ (this ▸ hu)
    · exact ((Fin.castSucc_lt_last _).ne (hd₁.2.trans hd₂.2.symm)).elim
    · exfalso
      have hp2_eq : p₂.1 = v_min := Fin.castSucc_injective m (hd₂.2.trans hd₁.2.symm)
      obtain ⟨u, hu⟩ := huniq_snk v_min hv_min hv_ne
      have hcard1 := D.hull_out v_min; rw [Finset.card_le_one] at hcard1
      have := hcard1 p₂ (Finset.mem_filter.mpr ⟨hp₂, hp2_eq⟩) (v_min, u)
        (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, rfl⟩)
      exact hnv₂ (this ▸ hu)
    · rfl
    · exact ((Fin.castSucc_lt_last _).ne (hd₁.2.trans hd₂.2.symm)).elim
    · exact ((Fin.castSucc_lt_last _).ne' (hd₁.2.trans hd₂.2.symm)).elim
    · exact ((Fin.castSucc_lt_last _).ne' (hd₁.2.trans hd₂.2.symm)).elim
    · rfl
  · -- hull_in
    intro v; rw [Finset.card_le_one]
    intro d₁ hd₁ d₂ hd₂
    simp only [Finset.mem_filter, hhull_eq] at hd₁ hd₂
    rcases hd₁.1 with ⟨p₁, hp₁, hnv₁, rfl⟩ | rfl | rfl <;>
      rcases hd₂.1 with ⟨p₂, hp₂, hnv₂, rfl⟩ | rfl | rfl
    · have hp_eq : p₁.2 = p₂.2 := Fin.castSucc_injective m (hd₁.2.trans hd₂.2.symm)
      have hcard1 := D.hull_in p₁.2; rw [Finset.card_le_one] at hcard1
      have := hcard1 p₁ (Finset.mem_filter.mpr ⟨hp₁, rfl⟩) p₂ (Finset.mem_filter.mpr ⟨hp₂, hp_eq.symm⟩)
      rw [this]
    · exact ((Fin.castSucc_lt_last _).ne (hd₁.2.trans hd₂.2.symm)).elim
    · exfalso
      have hp1_eq : p₁.2 = v_max := Fin.castSucc_injective m (hd₁.2.trans hd₂.2.symm)
      obtain ⟨u, hu⟩ := huniq_src v_max hv_max hv_ne.symm
      have hcard1 := D.hull_in v_max; rw [Finset.card_le_one] at hcard1
      have := hcard1 p₁ (Finset.mem_filter.mpr ⟨hp₁, hp1_eq⟩) (u, v_max)
        (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, rfl⟩)
      exact hnv₁ (this ▸ hu)
    · exact ((Fin.castSucc_lt_last _).ne' (hd₁.2.trans hd₂.2.symm)).elim
    · rfl
    · exact ((Fin.castSucc_lt_last _).ne' (hd₁.2.trans hd₂.2.symm)).elim
    · exfalso
      have hp2_eq : p₂.2 = v_max := Fin.castSucc_injective m (hd₂.2.trans hd₁.2.symm)
      obtain ⟨u, hu⟩ := huniq_src v_max hv_max hv_ne.symm
      have hcard1 := D.hull_in v_max; rw [Finset.card_le_one] at hcard1
      have := hcard1 p₂ (Finset.mem_filter.mpr ⟨hp₂, hp2_eq⟩) (u, v_max)
        (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, rfl⟩)
      exact hnv₂ (this ▸ hu)
    · exact ((Fin.castSucc_lt_last _).ne (hd₁.2.trans hd₂.2.symm)).elim
    · rfl
  · -- hull_bal
    intro v
    have hcard_eq_iff : ∀ (S₁ S₂ : Finset (Fin (m + 1) × Fin (m + 1))),
        S₁.card ≤ 1 → S₂.card ≤ 1 → (S₁.Nonempty ↔ S₂.Nonempty) → S₁.card = S₂.card := by
      intro S₁ S₂ h1 h2 hiff
      by_cases hne : S₁.Nonempty
      · have hne2 := hiff.mp hne
        have hc1 : 1 ≤ S₁.card := Finset.card_pos.mpr hne
        have hc2 : 1 ≤ S₂.card := Finset.card_pos.mpr hne2
        omega
      · have hne2 : ¬ S₂.Nonempty := fun h => hne (hiff.mpr h)
        rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.not_nonempty_iff_eq_empty.mp hne2]
    have hout_le : ((hullDirEdges tris').filter (fun d => d.1 = v)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro d₁ hd₁ d₂ hd₂
      simp only [Finset.mem_filter, hhull_eq] at hd₁ hd₂
      rcases hd₁.1 with ⟨p₁, hp₁, hnv₁, rfl⟩ | rfl | rfl <;>
        rcases hd₂.1 with ⟨p₂, hp₂, hnv₂, rfl⟩ | rfl | rfl
      · have hp_eq : p₁.1 = p₂.1 := Fin.castSucc_injective m (hd₁.2.trans hd₂.2.symm)
        have hcard1 := D.hull_out p₁.1; rw [Finset.card_le_one] at hcard1
        rw [hcard1 p₁ (Finset.mem_filter.mpr ⟨hp₁, rfl⟩) p₂ (Finset.mem_filter.mpr ⟨hp₂, hp_eq.symm⟩)]
      · exfalso
        have hp1_eq : p₁.1 = v_min := Fin.castSucc_injective m (hd₁.2.trans hd₂.2.symm)
        obtain ⟨u, hu⟩ := huniq_snk v_min hv_min hv_ne
        have hcard1 := D.hull_out v_min; rw [Finset.card_le_one] at hcard1
        exact hnv₁ ((hcard1 p₁ (Finset.mem_filter.mpr ⟨hp₁, hp1_eq⟩) (v_min, u)
          (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, rfl⟩)) ▸ hu)
      · exact ((Fin.castSucc_lt_last _).ne (hd₁.2.trans hd₂.2.symm)).elim
      · exfalso
        have hp2_eq : p₂.1 = v_min := Fin.castSucc_injective m (hd₂.2.trans hd₁.2.symm)
        obtain ⟨u, hu⟩ := huniq_snk v_min hv_min hv_ne
        have hcard1 := D.hull_out v_min; rw [Finset.card_le_one] at hcard1
        exact hnv₂ ((hcard1 p₂ (Finset.mem_filter.mpr ⟨hp₂, hp2_eq⟩) (v_min, u)
          (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, rfl⟩)) ▸ hu)
      · rfl
      · exact ((Fin.castSucc_lt_last _).ne (hd₁.2.trans hd₂.2.symm)).elim
      · exact ((Fin.castSucc_lt_last _).ne' (hd₁.2.trans hd₂.2.symm)).elim
      · exact ((Fin.castSucc_lt_last _).ne' (hd₁.2.trans hd₂.2.symm)).elim
      · rfl
    have hin_le : ((hullDirEdges tris').filter (fun d => d.2 = v)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro d₁ hd₁ d₂ hd₂
      simp only [Finset.mem_filter, hhull_eq] at hd₁ hd₂
      rcases hd₁.1 with ⟨p₁, hp₁, hnv₁, rfl⟩ | rfl | rfl <;>
        rcases hd₂.1 with ⟨p₂, hp₂, hnv₂, rfl⟩ | rfl | rfl
      · have hp_eq : p₁.2 = p₂.2 := Fin.castSucc_injective m (hd₁.2.trans hd₂.2.symm)
        have hcard1 := D.hull_in p₁.2; rw [Finset.card_le_one] at hcard1
        rw [hcard1 p₁ (Finset.mem_filter.mpr ⟨hp₁, rfl⟩) p₂ (Finset.mem_filter.mpr ⟨hp₂, hp_eq.symm⟩)]
      · exact ((Fin.castSucc_lt_last _).ne (hd₁.2.trans hd₂.2.symm)).elim
      · exfalso
        have hp1_eq : p₁.2 = v_max := Fin.castSucc_injective m (hd₁.2.trans hd₂.2.symm)
        obtain ⟨u, hu⟩ := huniq_src v_max hv_max hv_ne.symm
        have hcard1 := D.hull_in v_max; rw [Finset.card_le_one] at hcard1
        exact hnv₁ ((hcard1 p₁ (Finset.mem_filter.mpr ⟨hp₁, hp1_eq⟩) (u, v_max)
          (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, rfl⟩)) ▸ hu)
      · exact ((Fin.castSucc_lt_last _).ne' (hd₁.2.trans hd₂.2.symm)).elim
      · rfl
      · exact ((Fin.castSucc_lt_last _).ne' (hd₁.2.trans hd₂.2.symm)).elim
      · exfalso
        have hp2_eq : p₂.2 = v_max := Fin.castSucc_injective m (hd₂.2.trans hd₁.2.symm)
        obtain ⟨u, hu⟩ := huniq_src v_max hv_max hv_ne.symm
        have hcard1 := D.hull_in v_max; rw [Finset.card_le_one] at hcard1
        exact hnv₂ ((hcard1 p₂ (Finset.mem_filter.mpr ⟨hp₂, hp2_eq⟩) (u, v_max)
          (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, rfl⟩)) ▸ hu)
      · exact ((Fin.castSucc_lt_last _).ne (hd₁.2.trans hd₂.2.symm)).elim
      · rfl
    apply hcard_eq_iff _ _ hout_le hin_le
    by_cases hvl : v = Fin.last m
    · subst hvl
      exact ⟨fun _ => ⟨(v_min.castSucc, Fin.last m), Finset.mem_filter.mpr ⟨(hhull_eq _).mpr (Or.inr (Or.inl rfl)), rfl⟩⟩,
             fun _ => ⟨(Fin.last m, v_max.castSucc), Finset.mem_filter.mpr ⟨(hhull_eq _).mpr (Or.inr (Or.inr rfl)), rfl⟩⟩⟩
    · let i : Fin m := ⟨v.val, by have := v.isLt; have : v.val ≠ m := fun h => hvl (Fin.ext h); omega⟩
      have hveq : v = i.castSucc := Fin.ext rfl
      rw [hveq]
      by_cases hi_min : i = v_min
      · have h_in_old : ∃ p ∈ hullDirEdges D.tris, p.2 = v_min := by
          obtain ⟨u, hu⟩ := huniq_snk v_min hv_min hv_ne
          have hpos : 0 < ((hullDirEdges D.tris).filter (fun e => e.1 = v_min)).card :=
            Finset.card_pos.mpr ⟨(v_min, u), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, rfl⟩⟩
          rw [D.hull_bal v_min] at hpos
          obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
          exact ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
        obtain ⟨p, hp, hp2⟩ := h_in_old
        have hnv : p ∉ visEdges := fun hv => (hno_minmax p hv).1 hp2
        rw [hi_min]
        exact ⟨fun _ => ⟨(p.1.castSucc, p.2.castSucc), Finset.mem_filter.mpr
            ⟨(hhull_eq _).mpr (Or.inl ⟨p, hp, hnv, rfl⟩), by dsimp; rw [hp2]⟩⟩,
          fun _ => ⟨(v_min.castSucc, Fin.last m), Finset.mem_filter.mpr
            ⟨(hhull_eq _).mpr (Or.inr (Or.inl rfl)), rfl⟩⟩⟩
      · by_cases hi_max : i = v_max
        · have h_out_old : ∃ p ∈ hullDirEdges D.tris, p.1 = v_max := by
            obtain ⟨u, hu⟩ := huniq_src v_max hv_max hv_ne.symm
            have hpos : 0 < ((hullDirEdges D.tris).filter (fun e => e.2 = v_max)).card :=
              Finset.card_pos.mpr ⟨(u, v_max), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, rfl⟩⟩
            rw [← D.hull_bal v_max] at hpos
            obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
            exact ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
          obtain ⟨p, hp, hp1⟩ := h_out_old
          have hnv : p ∉ visEdges := fun hv => (hno_minmax p hv).2 hp1
          rw [hi_max]
          exact ⟨fun _ => ⟨(Fin.last m, v_max.castSucc), Finset.mem_filter.mpr
              ⟨(hhull_eq _).mpr (Or.inr (Or.inr rfl)), rfl⟩⟩,
            fun _ => ⟨(p.1.castSucc, p.2.castSucc), Finset.mem_filter.mpr
              ⟨(hhull_eq _).mpr (Or.inl ⟨p, hp, hnv, rfl⟩), by dsimp; rw [hp1]⟩⟩⟩
        · by_cases hi_vis : i ∈ visVerts
          · -- Interior vertex of visEdges: both old hull edges were in visEdges, so neither side nonempty!
            have hno1 : ¬ ((hullDirEdges tris').filter (fun d => d.1 = i.castSucc)).Nonempty := by
              rintro ⟨d, hd⟩
              simp only [Finset.mem_filter, hhull_eq] at hd
              rcases hd.1 with ⟨p, hp, hnv, rfl⟩ | rfl | rfl
              · have hp1 : p.1 = i := Fin.castSucc_injective m hd.2
                obtain ⟨u, hu⟩ := huniq_snk i hi_vis hi_max
                have hcard1 := D.hull_out i; rw [Finset.card_le_one] at hcard1
                exact hnv ((hcard1 p (Finset.mem_filter.mpr ⟨hp, hp1⟩) (i, u)
                  (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, rfl⟩)) ▸ hu)
              · exact hi_min (Fin.castSucc_injective m hd.2).symm
              · exact (Fin.castSucc_lt_last _).ne' hd.2
            have hno2 : ¬ ((hullDirEdges tris').filter (fun d => d.2 = i.castSucc)).Nonempty := by
              rintro ⟨d, hd⟩
              simp only [Finset.mem_filter, hhull_eq] at hd
              rcases hd.1 with ⟨p, hp, hnv, rfl⟩ | rfl | rfl
              · have hp2 : p.2 = i := Fin.castSucc_injective m hd.2
                obtain ⟨u, hu⟩ := huniq_src i hi_vis hi_min
                have hcard1 := D.hull_in i; rw [Finset.card_le_one] at hcard1
                exact hnv ((hcard1 p (Finset.mem_filter.mpr ⟨hp, hp2⟩) (u, i)
                  (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, rfl⟩)) ▸ hu)
              · exact (Fin.castSucc_lt_last _).ne' hd.2
              · exact hi_max (Fin.castSucc_injective m hd.2).symm
            exact ⟨fun h => (hno1 h).elim, fun h => (hno2 h).elim⟩
          · -- Not in visVerts: unchanged from D!
            have hnv1 : ∀ p ∈ hullDirEdges D.tris, p.1 = i → p ∉ visEdges := fun p _ hp1 hv =>
              hi_vis (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, hv, hp1⟩))
            have hnv2 : ∀ p ∈ hullDirEdges D.tris, p.2 = i → p ∉ visEdges := fun p _ hp2 hv =>
              hi_vis (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hv, hp2⟩))
            constructor
            · rintro ⟨d, hd⟩
              simp only [Finset.mem_filter, hhull_eq] at hd
              rcases hd.1 with ⟨p, hp, _, rfl⟩ | rfl | rfl
              · have hp1 : p.1 = i := Fin.castSucc_injective m hd.2
                have hpos : 0 < ((hullDirEdges D.tris).filter (fun e => e.1 = i)).card :=
                  Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hp1⟩⟩
                rw [D.hull_bal i] at hpos
                obtain ⟨p', hp'⟩ := Finset.card_pos.mp hpos
                obtain ⟨hp'_h, hp'_2⟩ := Finset.mem_filter.mp hp'
                exact ⟨(p'.1.castSucc, p'.2.castSucc), Finset.mem_filter.mpr
                  ⟨(hhull_eq _).mpr (Or.inl ⟨p', hp'_h, hnv2 p' hp'_h hp'_2, rfl⟩), by dsimp; rw [hp'_2]⟩⟩
              · exact (hi_min (Fin.castSucc_injective m hd.2).symm).elim
              · exact ((Fin.castSucc_lt_last _).ne' hd.2).elim
            · rintro ⟨d, hd⟩
              simp only [Finset.mem_filter, hhull_eq] at hd
              rcases hd.1 with ⟨p, hp, _, rfl⟩ | rfl | rfl
              · have hp2 : p.2 = i := Fin.castSucc_injective m hd.2
                have hpos : 0 < ((hullDirEdges D.tris).filter (fun e => e.2 = i)).card :=
                  Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hp2⟩⟩
                rw [← D.hull_bal i] at hpos
                obtain ⟨p', hp'⟩ := Finset.card_pos.mp hpos
                obtain ⟨hp'_h, hp'_1⟩ := Finset.mem_filter.mp hp'
                exact ⟨(p'.1.castSucc, p'.2.castSucc), Finset.mem_filter.mpr
                  ⟨(hhull_eq _).mpr (Or.inl ⟨p', hp'_h, hnv1 p' hp'_h hp'_1, rfl⟩), by dsimp; rw [hp'_1]⟩⟩
              · exact ((Fin.castSucc_lt_last _).ne' hd.2).elim
              · exact (hi_max (Fin.castSucc_injective m hd.2).symm).elim

/-- Any injective Fin n → ℝ × ℝ can be sorted strictly in lexLt order by a permutation. -/
lemma exists_lex_perm : ∀ {n : ℕ} (Q : Fin n → ℝ × ℝ), Function.Injective Q →
    ∃ e : Fin n ≃ Fin n, ∀ i j : Fin n, i < j → lexLt (Q (e i)) (Q (e j)) := by
  intro n
  induction n with
  | zero => intro Q _; exact ⟨Equiv.refl _, fun i => i.elim0⟩
  | succ m ih =>
    intro Q hQ
    -- Find the lexLt-maximum element of Fin (m + 1)
    have hmax_ex : ∃ imax : Fin (m + 1), ∀ j : Fin (m + 1), j ≠ imax → lexLt (Q j) (Q imax) := by
      have haux : ∀ s : Finset (Fin (m + 1)), s.Nonempty →
          ∃ im ∈ s, ∀ j ∈ s, j ≠ im → lexLt (Q j) (Q im) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro h; exact (Finset.not_nonempty_empty h).elim
        | insert a s ha ihs =>
          intro _
          by_cases hs : s.Nonempty
          · obtain ⟨im, him, hle⟩ := ihs hs
            rcases lexLt_trichotomy (Q a) (Q im) with h | h | h
            · refine ⟨im, Finset.mem_insert_of_mem him, fun j hj hne => ?_⟩
              rcases Finset.mem_insert.mp hj with rfl | hj'
              · exact h
              · exact hle j hj' hne
            · exfalso; exact ha (hQ h ▸ him)
            · refine ⟨a, Finset.mem_insert_self _ _, fun j hj hne => ?_⟩
              rcases Finset.mem_insert.mp hj with rfl | hj'
              · exact (hne rfl).elim
              · by_cases hjim : j = im
                · exact hjim ▸ h
                · exact lexLt_trans (hle j hj' hjim) h
          · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
            exact ⟨a, Finset.mem_singleton_self a, fun j hj hne => (hne (Finset.mem_singleton.mp hj)).elim⟩
      obtain ⟨im, _, hle⟩ := haux Finset.univ Finset.univ_nonempty
      exact ⟨im, fun j hne => hle j (Finset.mem_univ j) hne⟩
    obtain ⟨imax, himax⟩ := hmax_ex
    let sw : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap imax (Fin.last m)
    let Q' : Fin m → ℝ × ℝ := fun i => Q (sw i.castSucc)
    have hQ' : Function.Injective Q' := fun i j h =>
      Fin.castSucc_injective m (sw.injective (hQ h))
    obtain ⟨e0, he0⟩ := ih Q' hQ'
    let fwd : Fin (m + 1) → Fin (m + 1) := fun i =>
      if h : i.val < m then sw (e0 ⟨i.val, h⟩).castSucc else imax
    have hfwd_inj : Function.Injective fwd := by
      intro i j hij
      dsimp [fwd] at hij
      by_cases hi : i.val < m <;> by_cases hj : j.val < m <;> simp only [hi, hj, ↓reduceDIte] at hij
      · have := Fin.castSucc_injective m (sw.injective hij)
        have := e0.injective this
        exact Fin.ext (by simpa [Fin.ext_iff] using this)
      · have : sw (e0 ⟨i.val, hi⟩).castSucc = sw (Fin.last m) := by
          simpa [sw] using hij
        exact ((Fin.castSucc_lt_last _).ne (sw.injective this)).elim
      · have : sw (Fin.last m) = sw (e0 ⟨j.val, hj⟩).castSucc := by
          simpa [sw] using hij
        exact ((Fin.castSucc_lt_last _).ne' (sw.injective this)).elim
      · exact Fin.ext (by have := i.isLt; have := j.isLt; omega)
    let e : Fin (m + 1) ≃ Fin (m + 1) := Equiv.ofBijective fwd (Finite.injective_iff_bijective.mp hfwd_inj)
    refine ⟨e, fun i j hij => ?_⟩
    have hjlt := j.isLt
    have hilt : i.val < m := by have := Fin.lt_def.mp hij; omega
    by_cases hjm : j.val < m
    · have hei : e i = sw (e0 ⟨i.val, hilt⟩).castSucc := by dsimp [e, fwd]; simp [hilt]
      have hej : e j = sw (e0 ⟨j.val, hjm⟩).castSucc := by dsimp [e, fwd]; simp [hjm]
      rw [hei, hej]
      exact he0 ⟨i.val, hilt⟩ ⟨j.val, hjm⟩ (Fin.lt_def.mpr (Fin.lt_def.mp hij))
    · have hei : e i = sw (e0 ⟨i.val, hilt⟩).castSucc := by dsimp [e, fwd]; simp [hilt]
      have hej : e j = imax := by dsimp [e, fwd]; simp [hjm]
      rw [hei, hej]
      apply himax
      intro h
      have : sw (e0 ⟨i.val, hilt⟩).castSucc = sw (Fin.last m) := by simpa [sw] using h
      exact (Fin.castSucc_lt_last _).ne (sw.injective this)

/-- Existence of a ValidTri for any n ≥ 3 injective non-collinear point set in ℝ². -/
lemma exists_validTri {n : ℕ} (hn : 3 ≤ n) (Q : Fin n → ℝ × ℝ)
    (hQ : Function.Injective Q)
    (hnoncol : ∃ i j k : Fin n, orient (Q i) (Q j) (Q k) ≠ 0) :
    Nonempty (ValidTri Q) := by
  obtain ⟨e, he⟩ := exists_lex_perm Q hQ
  let Q' : Fin n → ℝ × ℝ := Q ∘ e
  have hnoncol' : ∃ i : Fin n, orient (Q' ⟨0, by omega⟩) (Q' ⟨1, by omega⟩) (Q' i) ≠ 0 := by
    by_contra hall; push Not at hall
    obtain ⟨i, j, k, hne⟩ := hnoncol
    have hlex01 : lexLt (Q' ⟨0, by omega⟩) (Q' ⟨1, by omega⟩) :=
      he ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.lt_def.mpr (by norm_num))
    have h01 : Q' ⟨0, by omega⟩ ≠ Q' ⟨1, by omega⟩ := fun h => by
      rcases hlex01 with h1 | ⟨_, h2⟩ <;> rw [h] at * <;> linarith
    obtain ⟨ti, hix, hiy⟩ := collinear_ratio h01 (hall (e.symm i))
    obtain ⟨tj, hjx, hjy⟩ := collinear_ratio h01 (hall (e.symm j))
    obtain ⟨tk, hkx, hky⟩ := collinear_ratio h01 (hall (e.symm k))
    have h0 : orient (Q i) (Q j) (Q k) = 0 := by
      have hi' : Q' (e.symm i) = Q i := by simp [Q']
      have hj' : Q' (e.symm j) = Q j := by simp [Q']
      have hk' : Q' (e.symm k) = Q k := by simp [Q']
      rw [hi'] at hix hiy; rw [hj'] at hjx hjy; rw [hk'] at hkx hky
      dsimp [orient]
      have h1 : (Q j).1 - (Q i).1 = (tj - ti) * ((Q' ⟨1, by omega⟩).1 - (Q' ⟨0, by omega⟩).1) := by linarith
      have h2 : (Q j).2 - (Q i).2 = (tj - ti) * ((Q' ⟨1, by omega⟩).2 - (Q' ⟨0, by omega⟩).2) := by linarith
      have h3 : (Q k).1 - (Q i).1 = (tk - ti) * ((Q' ⟨1, by omega⟩).1 - (Q' ⟨0, by omega⟩).1) := by linarith
      have h4 : (Q k).2 - (Q i).2 = (tk - ti) * ((Q' ⟨1, by omega⟩).2 - (Q' ⟨0, by omega⟩).2) := by linarith
      rw [h1, h2, h3, h4]; ring
    exact hne h0
  let S := Finset.univ.filter (fun i : Fin n => orient (Q' ⟨0, by omega⟩) (Q' ⟨1, by omega⟩) (Q' i) ≠ 0)
  have hSne : S.Nonempty := by
    obtain ⟨i, hi⟩ := hnoncol'
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  obtain ⟨k0, hk0_mem, hk0_min⟩ := Finset.exists_min_image S (fun i : Fin n => i.val) hSne
  have hk0_ne : orient (Q' ⟨0, by omega⟩) (Q' ⟨1, by omega⟩) (Q' k0) ≠ 0 := (Finset.mem_filter.mp hk0_mem).2
  have hk0_ge2 : 2 ≤ k0.val := by
    by_contra hlt; push Not at hlt
    have : k0.val = 0 ∨ k0.val = 1 := by omega
    rcases this with h | h
    · have : k0 = ⟨0, by omega⟩ := Fin.ext h
      rw [this, orient_self_outer] at hk0_ne; exact hk0_ne rfl
    · have : k0 = ⟨1, by omega⟩ := Fin.ext h
      rw [this, orient_self_right] at hk0_ne; exact hk0_ne rfl
  let k := k0.val
  have hk_lt : k < n := k0.isLt
  have hbase : Nonempty (ValidTri (fun i : Fin (k + 1) => Q' ⟨i.val, by omega⟩)) := by
    apply sweep_base_validTri hk0_ge2
    · intro i j hij; exact he ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (Fin.lt_def.mpr (Fin.lt_def.mp hij))
    · intro i
      by_contra hne
      have hmem : (⟨i.val, by omega⟩ : Fin n) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      have hle := hk0_min ⟨i.val, by omega⟩ hmem
      have hilt := i.isLt
      simp at hle; omega
    · simpa [Fin.last] using hk0_ne
  -- Induct from k + 1 up to n
  have hind : ∀ r : ℕ, (hr : k + 1 + r ≤ n) →
      Nonempty (ValidTri (fun i : Fin (k + 1 + r) => Q' ⟨i.val, by omega⟩)) := by
    intro r
    induction r with
    | zero => intro _; exact hbase
    | succ r ih =>
      intro hr
      obtain ⟨Dr⟩ := ih (by omega)
      exact sweep_step_validTri (by omega) (fun i : Fin (k + 1 + r + 1) => Q' ⟨i.val, by omega⟩)
        (fun i j hij => he ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (Fin.lt_def.mpr (Fin.lt_def.mp hij)))
        Dr
  obtain ⟨Dn⟩ := hind (n - (k + 1)) (by omega)
  have heq_len : k + 1 + (n - (k + 1)) = n := by omega
  have hcast : ∀ (a b : ℕ) (h : a = b) (f : Fin b → ℝ × ℝ),
      ValidTri (fun i : Fin a => f ⟨i.val, by omega⟩) → ValidTri f := by
    intro a b h; subst h; intro f D; exact D
  have Dn' : ValidTri (Q ∘ e) := hcast (k + 1 + (n - (k + 1))) n heq_len (Q ∘ e) Dn
  exact ⟨Dn'.reindex e⟩

/-! ### Part 5B: Hyperbolic Delaunay triangulation via lower convex hull lifting -/

noncomputable def planeVal (a b c : ℝ × ℝ) (za zb zc : ℝ) (x : ℝ × ℝ) : ℝ :=
  (orient x b c * za + orient a x c * zb + orient a b x * zc) / orient a b c

lemma planeVal_a {a b c : ℝ × ℝ} {za zb zc : ℝ} (h : orient a b c ≠ 0) :
    planeVal a b c za zb zc a = za := by
  dsimp [planeVal]
  rw [orient_self_left, orient_self_outer, zero_mul, zero_mul, add_zero, add_zero]
  exact mul_div_cancel_left₀ za h

lemma planeVal_b {a b c : ℝ × ℝ} {za zb zc : ℝ} (h : orient a b c ≠ 0) :
    planeVal a b c za zb zc b = zb := by
  dsimp [planeVal]
  rw [orient_self_left, orient_self_right, zero_mul, zero_mul, zero_add, add_zero]
  exact mul_div_cancel_left₀ zb h

lemma planeVal_c {a b c : ℝ × ℝ} {za zb zc : ℝ} (h : orient a b c ≠ 0) :
    planeVal a b c za zb zc c = zc := by
  dsimp [planeVal]
  rw [orient_self_outer, orient_self_right, zero_mul, zero_mul, zero_add, zero_add]
  exact mul_div_cancel_left₀ zc h

lemma planeVal_cyc (a b c : ℝ × ℝ) (za zb zc : ℝ) (x : ℝ × ℝ) :
    planeVal b c a zb zc za x = planeVal a b c za zb zc x := by
  dsimp [planeVal]
  have h1 : orient b c a = orient a b c := (orient_cyc a b c).symm
  have h2 : orient x c a = orient a x c := by dsimp [orient]; ring
  have h3 : orient b x a = orient a b x := by dsimp [orient]; ring
  have h4 : orient b c x = orient x b c := (orient_cyc x b c).symm
  rw [h1, h2, h3, h4]; ring

lemma planeVal_convex (a b c : ℝ × ℝ) (za zb zc : ℝ) (p q : ℝ × ℝ) (t : ℝ) :
    planeVal a b c za zb zc ((1 - t) * p.1 + t * q.1, (1 - t) * p.2 + t * q.2) =
      (1 - t) * planeVal a b c za zb zc p + t * planeVal a b c za zb zc q := by
  dsimp [planeVal]
  have h1 : orient ((1 - t) * p.1 + t * q.1, (1 - t) * p.2 + t * q.2) b c =
      (1 - t) * orient p b c + t * orient q b c := by dsimp [orient]; ring
  have h2 : orient a ((1 - t) * p.1 + t * q.1, (1 - t) * p.2 + t * q.2) c =
      (1 - t) * orient a p c + t * orient a q c := by dsimp [orient]; ring
  have h3 : orient a b ((1 - t) * p.1 + t * q.1, (1 - t) * p.2 + t * q.2) =
      (1 - t) * orient a b p + t * orient a b q := by dsimp [orient]; ring
  rw [h1, h2, h3]; ring

lemma planeVal_mkTri {n : ℕ} (Q : Fin n → ℝ × ℝ) (z : Fin n → ℝ) (a b c : Fin n) (x : ℝ × ℝ) :
    planeVal (Q (mkTri a b c).1) (Q (mkTri a b c).2.1) (Q (mkTri a b c).2.2)
      (z (mkTri a b c).1) (z (mkTri a b c).2.1) (z (mkTri a b c).2.2) x =
      planeVal (Q a) (Q b) (Q c) (z a) (z b) (z c) x := by
  dsimp [mkTri]; split_ifs
  · rfl
  · exact planeVal_cyc _ _ _ _ _ _ _
  · rw [planeVal_cyc, planeVal_cyc]

noncomputable def triWeight {n : ℕ} (Q : Fin n → ℝ × ℝ) (z : Fin n → ℝ)
    (t : Fin n × Fin n × Fin n) : ℝ :=
  orient (Q t.1) (Q t.2.1) (Q t.2.2) * (z t.1 + z t.2.1 + z t.2.2)

lemma triWeight_mkTri {n : ℕ} (Q : Fin n → ℝ × ℝ) (z : Fin n → ℝ) (a b c : Fin n) :
    triWeight Q z (mkTri a b c) = orient (Q a) (Q b) (Q c) * (z a + z b + z c) := by
  dsimp [triWeight, mkTri]; split_ifs
  · rfl
  · rw [← orient_cyc]; ring
  · rw [orient_cyc]; ring

noncomputable def totalWeight {n : ℕ} (Q : Fin n → ℝ × ℝ) (z : Fin n → ℝ)
    (tris : Finset (Fin n × Fin n × Fin n)) : ℝ :=
  ∑ t ∈ tris, triWeight Q z t

lemma flip_weight_diff {a b c d : ℝ × ℝ} {za zb zc zd : ℝ} (habc : orient a b c ≠ 0) :
    orient a b d * (za + zb + zd) + orient b c d * (zb + zc + zd) -
      (orient a b c * (za + zb + zc) + orient a c d * (za + zc + zd)) =
      orient a b c * (zd - planeVal a b c za zb zc d) := by
  dsimp [planeVal]
  rw [mul_sub, mul_div_cancel₀ _ habc]
  dsimp [orient]; ring

/-- Strict convexity of the hemisphere lift liftZ on Klein coordinates via mink_ge_one. -/
lemma liftZ_strict_convex {p0 p1 p2 p3 : Vec3}
    (h0 : isHPoint p0) (h1 : isHPoint p1) (h2 : isHPoint p2) (h3 : isHPoint p3)
    (hne : p1 ≠ p3) {l1 l2 l3 : ℝ}
    (hl1 : 0 < l1) (hl2 : 0 ≤ l2) (hl3 : 0 < l3) (hsum : l1 + l2 + l3 = 1)
    (hx : (klein p0).1 = l1 * (klein p1).1 + l2 * (klein p2).1 + l3 * (klein p3).1)
    (hy : (klein p0).2 = l1 * (klein p1).2 + l2 * (klein p2).2 + l3 * (klein p3).2) :
    liftZ p0 < l1 * liftZ p1 + l2 * liftZ p2 + l3 * liftZ p3 := by
  have ht0 : 0 < p0.t := by linarith [h0.1]
  have ht1 : 0 < p1.t := by linarith [h1.1]
  have ht2 : 0 < p2.t := by linarith [h2.1]
  have ht3 : 0 < p3.t := by linarith [h3.1]
  let w1 := l1 / p1.t
  let w2 := l2 / p2.t
  let w3 := l3 / p3.t
  have hw1 : 0 < w1 := div_pos hl1 ht1
  have hw2 : 0 ≤ w2 := div_nonneg hl2 ht2.le
  have hw3 : 0 < w3 := div_pos hl3 ht3
  have hVt : w1 * p1.t + w2 * p2.t + w3 * p3.t = 1 := by
    dsimp [w1, w2, w3]
    rw [div_mul_cancel₀ _ ht1.ne', div_mul_cancel₀ _ ht2.ne', div_mul_cancel₀ _ ht3.ne', hsum]
  have hVx : w1 * p1.x + w2 * p2.x + w3 * p3.x = p0.x / p0.t := by
    dsimp [klein] at hx; dsimp [w1, w2, w3]
    rw [hx]; ring
  have hVy : w1 * p1.y + w2 * p2.y + w3 * p3.y = p0.y / p0.t := by
    dsimp [klein] at hy; dsimp [w1, w2, w3]
    rw [hy]; ring
  have hV_sq : (w1 * p1.t + w2 * p2.t + w3 * p3.t) ^ 2 -
      (w1 * p1.x + w2 * p2.x + w3 * p3.x) ^ 2 -
      (w1 * p1.y + w2 * p2.y + w3 * p3.y) ^ 2 = (liftZ p0) ^ 2 := by
    rw [hVt, hVx, hVy]; dsimp [liftZ]
    have h0eq : p0.t ^ 2 - p0.x ^ 2 - p0.y ^ 2 = 1 := h0.2
    field_simp [ht0.ne']; linarith
  have hexpand : (w1 * p1.t + w2 * p2.t + w3 * p3.t) ^ 2 -
      (w1 * p1.x + w2 * p2.x + w3 * p3.x) ^ 2 -
      (w1 * p1.y + w2 * p2.y + w3 * p3.y) ^ 2 =
      (w1 + w2 + w3) ^ 2 +
      2 * w1 * w2 * (mink p1 p2 - 1) +
      2 * w2 * w3 * (mink p2 p3 - 1) +
      2 * w1 * w3 * (mink p1 p3 - 1) := by
    dsimp [mink]
    have e1 : p1.t ^ 2 - p1.x ^ 2 - p1.y ^ 2 = 1 := h1.2
    have e2 : p2.t ^ 2 - p2.x ^ 2 - p2.y ^ 2 = 1 := h2.2
    have e3 : p3.t ^ 2 - p3.x ^ 2 - p3.y ^ 2 = 1 := h3.2
    linear_combination w1 ^ 2 * e1 + w2 ^ 2 * e2 + w3 ^ 2 * e3
  have hm12 : 1 ≤ mink p1 p2 := mink_ge_one h1 h2
  have hm23 : 1 ≤ mink p2 p3 := mink_ge_one h2 h3
  have hm13 : 1 < mink p1 p3 :=
    (mink_ge_one h1 h3).lt_of_ne' (fun h => hne ((mink_eq_one_iff h1 h3).mp h))
  have hgt : (w1 + w2 + w3) ^ 2 < (liftZ p0) ^ 2 := by
    rw [← hV_sq, hexpand]
    have t1 : 0 ≤ 2 * w1 * w2 * (mink p1 p2 - 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hw1.le) hw2) (by linarith)
    have t2 : 0 ≤ 2 * w2 * w3 * (mink p2 p3 - 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hw2) hw3.le) (by linarith)
    have t3 : 0 < 2 * w1 * w3 * (mink p1 p3 - 1) :=
      mul_pos (mul_pos (mul_pos (by norm_num) hw1) hw3) (by linarith)
    linarith
  have hneg0 : liftZ p0 < 0 := by dsimp [liftZ]; exact div_neg_of_neg_of_pos (by norm_num) ht0
  have hrhs_eq : l1 * liftZ p1 + l2 * liftZ p2 + l3 * liftZ p3 = -(w1 + w2 + w3) := by
    dsimp [liftZ, w1, w2, w3]; ring
  rw [hrhs_eq]
  have hpos_w : 0 < w1 + w2 + w3 := by linarith
  nlinarith only [hgt, hneg0, hpos_w]

/-- If d lies strictly below the lifted plane of triangle abc, then quad abcd is strictly convex. -/
lemma strict_convex_of_below_plane {n : ℕ} {p : Fin n → Vec3}
    (hp : ∀ i, isHPoint (p i)) (hp_inj : Function.Injective p) {a b c d : Fin n}
    (habc : 0 < orient (klein (p a)) (klein (p b)) (klein (p c)))
    (hacd : 0 < orient (klein (p a)) (klein (p c)) (klein (p d)))
    (hbelow : liftZ (p d) < planeVal (klein (p a)) (klein (p b)) (klein (p c))
      (liftZ (p a)) (liftZ (p b)) (liftZ (p c)) (klein (p d))) :
    0 < orient (klein (p a)) (klein (p b)) (klein (p d)) ∧
    0 < orient (klein (p b)) (klein (p c)) (klein (p d)) := by
  let Q : Fin n → ℝ × ℝ := fun i => klein (p i)
  let z : Fin n → ℝ := fun i => liftZ (p i)
  have hquad : orient (Q a) (Q b) (Q d) + orient (Q b) (Q c) (Q d) =
      orient (Q a) (Q b) (Q c) + orient (Q a) (Q c) (Q d) := by dsimp [orient]; ring
  have hbd_ne : p b ≠ p d := by
    intro h; have : b = d := hp_inj h; subst this
    have : orient (Q a) (Q c) (Q b) = -orient (Q a) (Q b) (Q c) := orient_swap _ _ _
    linarith
  have hbelow' : orient (Q a) (Q b) (Q c) * z d <
      orient (Q d) (Q b) (Q c) * z a + orient (Q a) (Q d) (Q c) * z b +
      orient (Q a) (Q b) (Q d) * z c := by
    have := (lt_div_iff₀ habc).mp hbelow
    linarith
  constructor
  · by_contra hle; push Not at hle
    have hbcd : 0 < orient (Q b) (Q c) (Q d) := by linarith
    let l1 := orient (Q a) (Q c) (Q d) / orient (Q b) (Q c) (Q d)
    let l2 := (-orient (Q a) (Q b) (Q d)) / orient (Q b) (Q c) (Q d)
    let l3 := orient (Q a) (Q b) (Q c) / orient (Q b) (Q c) (Q d)
    have hsum : l1 + l2 + l3 = 1 := by
      dsimp [l1, l2, l3]; field_simp [hbcd.ne']; linarith
    have hcram := orient_cramer (Q b) (Q c) (Q d) (Q a)
    have hx : (Q a).1 = l1 * (Q b).1 + l2 * (Q c).1 + l3 * (Q d).1 := by
      have o1 : orient (Q a) (Q c) (Q d) = orient (Q a) (Q c) (Q d) := rfl
      have o2 : orient (Q b) (Q a) (Q d) = -orient (Q a) (Q b) (Q d) := by dsimp [orient]; ring
      have o3 : orient (Q b) (Q c) (Q a) = orient (Q a) (Q b) (Q c) := by dsimp [orient]; ring
      dsimp [l1, l2, l3]; field_simp [hbcd.ne']; rw [o2, o3] at hcram; linarith [hcram.1]
    have hy : (Q a).2 = l1 * (Q b).2 + l2 * (Q c).2 + l3 * (Q d).2 := by
      have o2 : orient (Q b) (Q a) (Q d) = -orient (Q a) (Q b) (Q d) := by dsimp [orient]; ring
      have o3 : orient (Q b) (Q c) (Q a) = orient (Q a) (Q b) (Q c) := by dsimp [orient]; ring
      dsimp [l1, l2, l3]; field_simp [hbcd.ne']; rw [o2, o3] at hcram; linarith [hcram.2]
    have hlt := liftZ_strict_convex (hp a) (hp b) (hp c) (hp d) hbd_ne
      (div_pos hacd hbcd) (div_nonneg (by linarith) hbcd.le) (div_pos habc hbcd) hsum hx hy
    have hmul : orient (Q b) (Q c) (Q d) * z a <
        orient (Q a) (Q c) (Q d) * z b + (-orient (Q a) (Q b) (Q d)) * z c +
        orient (Q a) (Q b) (Q c) * z d := by
      have h1 := mul_lt_mul_of_pos_left hlt hbcd
      dsimp [l1, l2, l3, z] at h1 ⊢
      have heq : orient (Q b) (Q c) (Q d) *
          (orient (Q a) (Q c) (Q d) / orient (Q b) (Q c) (Q d) * liftZ (p b) +
           -orient (Q a) (Q b) (Q d) / orient (Q b) (Q c) (Q d) * liftZ (p c) +
           orient (Q a) (Q b) (Q c) / orient (Q b) (Q c) (Q d) * liftZ (p d)) =
          orient (Q a) (Q c) (Q d) * liftZ (p b) + -orient (Q a) (Q b) (Q d) * liftZ (p c) +
          orient (Q a) (Q b) (Q c) * liftZ (p d) := by field_simp [hbcd.ne']
      linarith
    have h1 : orient (Q d) (Q b) (Q c) = orient (Q b) (Q c) (Q d) := by dsimp [orient]; ring
    have h2 : orient (Q a) (Q d) (Q c) = -orient (Q a) (Q c) (Q d) := by dsimp [orient]; ring
    rw [h1, h2] at hbelow'; linarith
  · by_contra hle; push Not at hle
    have habd : 0 < orient (Q a) (Q b) (Q d) := by linarith
    let l1 := orient (Q a) (Q c) (Q d) / orient (Q a) (Q b) (Q d)
    let l2 := (-orient (Q b) (Q c) (Q d)) / orient (Q a) (Q b) (Q d)
    let l3 := orient (Q a) (Q b) (Q c) / orient (Q a) (Q b) (Q d)
    have hsum : l1 + l2 + l3 = 1 := by
      dsimp [l1, l2, l3]; field_simp [habd.ne']; linarith
    have hcram := orient_cramer (Q a) (Q b) (Q d) (Q c)
    have hx : (Q c).1 = l1 * (Q b).1 + l2 * (Q a).1 + l3 * (Q d).1 := by
      have o1 : orient (Q c) (Q b) (Q d) = -orient (Q b) (Q c) (Q d) := by dsimp [orient]; ring
      have o2 : orient (Q a) (Q c) (Q d) = orient (Q a) (Q c) (Q d) := rfl
      have o3 : orient (Q a) (Q b) (Q c) = orient (Q a) (Q b) (Q c) := rfl
      dsimp [l1, l2, l3]; field_simp [habd.ne']; rw [o1] at hcram; linarith [hcram.1]
    have hy : (Q c).2 = l1 * (Q b).2 + l2 * (Q a).2 + l3 * (Q d).2 := by
      have o1 : orient (Q c) (Q b) (Q d) = -orient (Q b) (Q c) (Q d) := by dsimp [orient]; ring
      dsimp [l1, l2, l3]; field_simp [habd.ne']; rw [o1] at hcram; linarith [hcram.2]
    have hlt := liftZ_strict_convex (hp c) (hp b) (hp a) (hp d) hbd_ne
      (div_pos hacd habd) (div_nonneg (by linarith) habd.le) (div_pos habc habd) hsum hx hy
    have hmul : orient (Q a) (Q b) (Q d) * z c <
        orient (Q a) (Q c) (Q d) * z b + (-orient (Q b) (Q c) (Q d)) * z a +
        orient (Q a) (Q b) (Q c) * z d := by
      have h1 := mul_lt_mul_of_pos_left hlt habd
      dsimp [l1, l2, l3, z] at h1 ⊢
      have heq : orient (Q a) (Q b) (Q d) *
          (orient (Q a) (Q c) (Q d) / orient (Q a) (Q b) (Q d) * liftZ (p b) +
           -orient (Q b) (Q c) (Q d) / orient (Q a) (Q b) (Q d) * liftZ (p a) +
           orient (Q a) (Q b) (Q c) / orient (Q a) (Q b) (Q d) * liftZ (p d)) =
          orient (Q a) (Q c) (Q d) * liftZ (p b) + -orient (Q b) (Q c) (Q d) * liftZ (p a) +
          orient (Q a) (Q b) (Q c) * liftZ (p d) := by field_simp [habd.ne']
      linarith
    have h1 : orient (Q d) (Q b) (Q c) = orient (Q b) (Q c) (Q d) := by dsimp [orient]; ring
    have h2 : orient (Q a) (Q d) (Q c) = -orient (Q a) (Q c) (Q d) := by dsimp [orient]; ring
    rw [h1, h2] at hbelow'; linarith

set_option maxHeartbeats 600000 in
/-- Flipping diagonal ac to bd in a strictly convex quadrilateral of a ValidTri produces a ValidTri. -/
noncomputable def flipTri {n : ℕ} {Q : Fin n → ℝ × ℝ} (D : ValidTri Q)
    {t₁ t₂ : Fin n × Fin n × Fin n} {a b c d : Fin n}
    (ht₁ : t₁ ∈ D.tris) (ht₂ : t₂ ∈ D.tris)
    (heq₁ : t₁ = mkTri a b c) (heq₂ : t₂ = mkTri a c d)
    (habd : 0 < orient (Q a) (Q b) (Q d)) (hbcd : 0 < orient (Q b) (Q c) (Q d)) :
    { D' : ValidTri Q //
      D'.tris = ((D.tris.erase t₁).erase t₂) ∪ {mkTri a b d, mkTri b c d} ∧
      t₁ ≠ t₂ ∧ mkTri a b d ∉ D.tris ∧ mkTri b c d ∉ D.tris ∧
      mkTri a b d ≠ mkTri b c d } := by
  have habc : 0 < orient (Q a) (Q b) (Q c) := by
    have hcan := (D.canon t₁ ht₁).2.2
    rw [heq₁] at hcan; dsimp [mkTri] at hcan
    split_ifs at hcan <;> [exact hcan; (rw [← orient_cyc] at hcan; exact hcan); (rw [orient_cyc] at hcan; exact hcan)]
  have hacd : 0 < orient (Q a) (Q c) (Q d) := by
    have hcan := (D.canon t₂ ht₂).2.2
    rw [heq₂] at hcan; dsimp [mkTri] at hcan
    split_ifs at hcan <;> [exact hcan; (rw [← orient_cyc] at hcan; exact hcan); (rw [orient_cyc] at hcan; exact hcan)]
  have hne_ab : a ≠ b := fun h => by rw [h, orient_self_left] at habc; linarith
  have hne_bc : b ≠ c := fun h => by rw [h, orient_self_right] at habc; linarith
  have hne_ac : a ≠ c := fun h => by rw [h, orient_self_outer] at habc; linarith
  have hne_cd : c ≠ d := fun h => by rw [h, orient_self_right] at hacd; linarith
  have hne_da : d ≠ a := fun h => by rw [h, orient_self_outer] at hacd; linarith
  have hne_bd : b ≠ d := fun h => by rw [h, orient_self_right] at habd; linarith
  have hdir1 : triDirEdges t₁ = {(a, b), (b, c), (c, a)} := by rw [heq₁, triDirEdges_mkTri]
  have hdir2 : triDirEdges t₂ = {(a, c), (c, d), (d, a)} := by rw [heq₂, triDirEdges_mkTri]
  let t₁' := mkTri a b d
  let t₂' := mkTri b c d
  have hdir1' : triDirEdges t₁' = {(a, b), (b, d), (d, a)} := triDirEdges_mkTri a b d
  have hdir2' : triDirEdges t₂' = {(b, c), (c, d), (d, b)} := triDirEdges_mkTri b c d
  have ht12_ne : t₁ ≠ t₂ := by
    intro h
    have hm : (a, b) ∈ triDirEdges t₂ := by rw [← h, hdir1]; simp
    rw [hdir2] at hm; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
    rcases hm with ⟨_, h1⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hne_bc h1
    · exact hne_ac h1
    · exact hne_da h1.symm
  have ht1'_not : t₁' ∉ D.tris := by
    intro hm
    have heq := D.edge_unique (a, b) t₁ ht₁ t₁' hm (by rw [hdir1]; simp) (by rw [hdir1']; simp)
    have hmem : (b, d) ∈ triDirEdges t₁ := by rw [heq, hdir1']; simp
    rw [hdir1] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨h1, _⟩ | ⟨_, h1⟩ | ⟨h1, _⟩
    · exact hne_ab h1.symm
    · exact hne_cd h1.symm
    · exact hne_bc h1
  have ht2'_not : t₂' ∉ D.tris := by
    intro hm
    have heq := D.edge_unique (b, c) t₁ ht₁ t₂' hm (by rw [hdir1]; simp) (by rw [hdir2']; simp)
    have hmem : (c, d) ∈ triDirEdges t₁ := by rw [heq, hdir2']; simp
    rw [hdir1] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1⟩
    · exact hne_ac h1.symm
    · exact hne_bc h1.symm
    · exact hne_da h1
  have ht12'_ne : t₁' ≠ t₂' := by
    intro h
    have hm : (a, b) ∈ triDirEdges t₂' := by rw [← h, hdir1']; simp
    rw [hdir2'] at hm; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
    rcases hm with ⟨h1, _⟩ | ⟨_, h1⟩ | ⟨h1, _⟩
    · exact hne_ab h1
    · exact hne_bd h1
    · exact hne_da h1.symm
  let base := (D.tris.erase t₁).erase t₂
  let tris' := base ∪ {t₁', t₂'}
  have hmem_base : ∀ t, t ∈ base ↔ t ∈ D.tris ∧ t ≠ t₁ ∧ t ≠ t₂ := by
    intro t; simp only [base, Finset.mem_erase]; tauto
  -- Check that no other triangle in base contains any of (a,b),(b,c),(c,d),(d,a),(c,a),(a,c)
  have hbase_no_old : ∀ t ∈ base, ∀ e ∈ ({(a, b), (b, c), (c, d), (d, a), (c, a), (a, c)} : Finset (Fin n × Fin n)),
      e ∉ triDirEdges t := by
    intro t ht e he hmem
    obtain ⟨htD, hnt1, hnt2⟩ := (hmem_base t).mp ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hnt1 (D.edge_unique _ t htD t₁ ht₁ hmem (by rw [hdir1]; simp))
    · exact hnt1 (D.edge_unique _ t htD t₁ ht₁ hmem (by rw [hdir1]; simp))
    · exact hnt2 (D.edge_unique _ t htD t₂ ht₂ hmem (by rw [hdir2]; simp))
    · exact hnt2 (D.edge_unique _ t htD t₂ ht₂ hmem (by rw [hdir2]; simp))
    · exact hnt1 (D.edge_unique _ t htD t₁ ht₁ hmem (by rw [hdir1]; simp))
    · exact hnt2 (D.edge_unique _ t htD t₂ ht₂ hmem (by rw [hdir2]; simp))
  -- Prove mkEdge b d ∉ edgesOf D.tris (hence (b, d) and (d, b) ∉ dirEdgesOf base)
  have hbd_not_edge : mkEdge b d ∉ edgesOf D.tris := by
    intro hmem
    obtain ⟨t₃, ht₃, he₃⟩ := Finset.mem_biUnion.mp hmem
    have ht3_ne1 : t₃ ≠ t₁ := by
      intro h; rw [h, heq₁, triEdges_mkTri] at he₃
      simp only [Finset.mem_insert, Finset.mem_singleton] at he₃
      rcases he₃ with heq | heq | heq <;> rw [mkEdge_eq_iff] at heq <;>
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hne_ab h1.symm
      · exact hne_da h2
      · exact hne_cd h2.symm
      · exact hne_bc h1
      · exact hne_bc h1
      · exact hne_cd h2.symm
    have ht3_ne2 : t₃ ≠ t₂ := by
      intro h; rw [h, heq₂, triEdges_mkTri] at he₃
      simp only [Finset.mem_insert, Finset.mem_singleton] at he₃
      rcases he₃ with heq | heq | heq <;> rw [mkEdge_eq_iff] at heq <;>
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hne_ab h1.symm
      · exact hne_bc h1
      · exact hne_bc h1
      · exact hne_cd h2.symm
      · exact hne_bd h1
      · exact hne_ab h1.symm
    have hcan₃ := D.canon t₃ ht₃
    -- Find w₃ and orientation of (b, d) in t₃
    have hbd_vert : (b = t₃.1 ∨ b = t₃.2.1 ∨ b = t₃.2.2) ∧ (d = t₃.1 ∨ d = t₃.2.1 ∨ d = t₃.2.2) := by
      dsimp [triEdges] at he₃; simp only [Finset.mem_insert, Finset.mem_singleton] at he₃
      rcases he₃ with h | h | h <;> rw [mkEdge_eq_iff] at h <;>
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst h1 <;> subst h2 <;> tauto
    -- Pick X on open segment (b, d) inside triOpen Q t₂
    have hsum_ac : 0 < orient (Q a) (Q b) (Q c) + orient (Q a) (Q c) (Q d) := by linarith
    let mu0 := orient (Q a) (Q b) (Q c) / (orient (Q a) (Q b) (Q c) + orient (Q a) (Q c) (Q d))
    have hmu0_pos : 0 < mu0 := div_pos habc hsum_ac
    have hmu0_lt1 : mu0 < 1 := by dsimp [mu0]; rw [div_lt_one hsum_ac]; linarith
    let mu := (mu0 + 1) / 2
    have hmu_gt : mu0 < mu := by dsimp [mu]; linarith
    have hmu_pos : 0 < mu := by linarith
    have hmu_lt1 : mu < 1 := by dsimp [mu]; linarith
    let X : ℝ × ℝ := ((1 - mu) * (Q b).1 + mu * (Q d).1, (1 - mu) * (Q b).2 + mu * (Q d).2)
    have hX_in_t2 : X ∈ triOpen Q t₂ := by
      rw [heq₂, triOpen_mkTri]
      have h1 : 0 < orient X (Q c) (Q d) := by
        have : orient X (Q c) (Q d) = (1 - mu) * orient (Q b) (Q c) (Q d) := by dsimp [X, orient]; ring
        rw [this]; exact mul_pos (by linarith) hbcd
      have h2 : 0 < orient (Q a) X (Q d) := by
        have : orient (Q a) X (Q d) = (1 - mu) * orient (Q a) (Q b) (Q d) := by dsimp [X, orient]; ring
        rw [this]; exact mul_pos (by linarith) habd
      have h3 : 0 < orient (Q a) (Q c) X := by
        have : orient (Q a) (Q c) X = (mu - mu0) * (orient (Q a) (Q b) (Q c) + orient (Q a) (Q c) (Q d)) := by
          dsimp [X, mu0]; rw [orient_convex_right]
          have hswap : orient (Q a) (Q c) (Q b) = -orient (Q a) (Q b) (Q c) := orient_swap _ _ _
          rw [hswap]; field_simp [hsum_ac.ne']; ring
        rw [this]; exact mul_pos (by linarith) hsum_ac
      exact ⟨h1, h2, h3⟩
    -- Now move X slightly toward the third vertex w₃ of t₃ so Y ∈ triOpen Q t₂ ∩ triOpen Q t₃
    let w₃ : Fin n := if t₃.1 ≠ b ∧ t₃.1 ≠ d then t₃.1 else if t₃.2.1 ≠ b ∧ t₃.2.1 ≠ d then t₃.2.1 else t₃.2.2
    have hX_cl3 : X ∈ triClosed Q t₃ := by
      have ht3_v : Q t₃.1 ∈ triClosed Q t₃ ∧ Q t₃.2.1 ∈ triClosed Q t₃ ∧ Q t₃.2.2 ∈ triClosed Q t₃ :=
        ⟨triClosed_iff_edges.mpr ⟨by rw [orient_self_outer], by rw [← orient_cyc]; exact hcan₃.2.2.le, by rw [orient_self_right]⟩,
         triClosed_iff_edges.mpr ⟨by rw [orient_self_right], by rw [orient_self_outer], by rw [orient_cyc]; exact hcan₃.2.2.le⟩,
         triClosed_iff_edges.mpr ⟨hcan₃.2.2.le, by rw [orient_self_right], by rw [orient_self_outer]⟩⟩
      have hb3 : Q b ∈ triClosed Q t₃ := by rcases hbd_vert.1 with h | h | h <;> rw [h]; exacts [ht3_v.1, ht3_v.2.1, ht3_v.2.2]
      have hd3 : Q d ∈ triClosed Q t₃ := by rcases hbd_vert.2 with h | h | h <;> rw [h]; exacts [ht3_v.1, ht3_v.2.1, ht3_v.2.2]
      rw [triClosed_iff_edges] at hb3 hd3 ⊢
      exact ⟨by dsimp [X]; rw [orient_convex_right]; exact add_nonneg (mul_nonneg (by linarith) hb3.1) (mul_nonneg hmu_pos.le hd3.1),
             by dsimp [X]; rw [orient_convex_right]; exact add_nonneg (mul_nonneg (by linarith) hb3.2.1) (mul_nonneg hmu_pos.le hd3.2.1),
             by dsimp [X]; rw [orient_convex_right]; exact add_nonneg (mul_nonneg (by linarith) hb3.2.2) (mul_nonneg hmu_pos.le hd3.2.2)⟩
    let C3 : ℝ × ℝ := (((Q t₃.1).1 + (Q t₃.2.1).1 + (Q t₃.2.2).1) / 3,
                        ((Q t₃.1).2 + (Q t₃.2.1).2 + (Q t₃.2.2).2) / 3)
    have hC3_open : C3 ∈ triOpen Q t₃ := by
      rw [triOpen_iff_edges]
      have e1 : orient (Q t₃.1) (Q t₃.2.1) C3 = orient (Q t₃.1) (Q t₃.2.1) (Q t₃.2.2) / 3 := by dsimp [orient, C3]; ring
      have e2 : orient (Q t₃.2.1) (Q t₃.2.2) C3 = orient (Q t₃.1) (Q t₃.2.1) (Q t₃.2.2) / 3 := by dsimp [orient, C3]; ring
      have e3 : orient (Q t₃.2.2) (Q t₃.1) C3 = orient (Q t₃.1) (Q t₃.2.1) (Q t₃.2.2) / 3 := by dsimp [orient, C3]; ring
      exact ⟨by linarith [hcan₃.2.2], by linarith [hcan₃.2.2], by linarith [hcan₃.2.2]⟩
    -- For tiny ε ∈ (0, 1), Y ε = (1 - ε) * X + ε * C3 lies in BOTH triOpen Q t₂ and triOpen Q t₃!
    let Y : ℝ → ℝ × ℝ := fun ε => ((1 - ε) * X.1 + ε * C3.1, (1 - ε) * X.2 + ε * C3.2)
    have hcont_Y : ∀ u v : ℝ × ℝ, Continuous (fun ε => orient u v (Y ε)) := fun u v => by
      dsimp [orient, Y]; fun_prop
    rw [triOpen_iff_edges] at hX_in_t2
    have hev1 := (hcont_Y (Q t₂.1) (Q t₂.2.1)).continuousAt (x := (0 : ℝ)) |>.eventually
      (by simpa [Y] using lt_mem_nhds hX_in_t2.1)
    have hev2 := (hcont_Y (Q t₂.2.1) (Q t₂.2.2)).continuousAt (x := (0 : ℝ)) |>.eventually
      (by simpa [Y] using lt_mem_nhds hX_in_t2.2.1)
    have hev3 := (hcont_Y (Q t₂.2.2) (Q t₂.1)).continuousAt (x := (0 : ℝ)) |>.eventually
      (by simpa [Y] using lt_mem_nhds hX_in_t2.2.2)
    have hall := hev1.and (hev2.and hev3)
    rw [Metric.eventually_nhds_iff] at hall
    obtain ⟨r, hr, hball⟩ := hall
    let ε := min (1 / 2) (r / 2)
    have hε0 : 0 < ε := lt_min (by norm_num) (by linarith)
    have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hdist : dist ε 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε0]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    obtain ⟨o1, o2, o3⟩ := hball hdist
    have hY_t2 : Y ε ∈ triOpen Q t₂ := triOpen_iff_edges.mpr ⟨o1, o2, o3⟩
    have hY_t3 : Y ε ∈ triOpen Q t₃ := by
      rw [triOpen_iff_edges] at hC3_open ⊢; rw [triClosed_iff_edges] at hX_cl3
      refine ⟨by dsimp [Y]; rw [orient_convex_right]; linarith [mul_nonneg (by linarith : 0 ≤ 1 - ε) hX_cl3.1, mul_pos hε0 hC3_open.1],
              by dsimp [Y]; rw [orient_convex_right]; linarith [mul_nonneg (by linarith : 0 ≤ 1 - ε) hX_cl3.2.1, mul_pos hε0 hC3_open.2.1],
              by dsimp [Y]; rw [orient_convex_right]; linarith [mul_nonneg (by linarith : 0 ≤ 1 - ε) hX_cl3.2.2, mul_pos hε0 hC3_open.2.2]⟩
    exact Set.disjoint_left.mp (D.disjoint_open t₂ ht₂ t₃ ht₃ ht3_ne2.symm) hY_t2 hY_t3
  have hbase_no_bd : ∀ t ∈ base, (b, d) ∉ triDirEdges t ∧ (d, b) ∉ triDirEdges t := by
    intro t ht
    have htD := ((hmem_base t).mp ht).1
    have hnot : mkEdge b d ∉ triEdges t := fun h => hbd_not_edge (Finset.mem_biUnion.mpr ⟨t, htD, h⟩)
    constructor
    · intro hm; apply hnot
      dsimp [triDirEdges] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      dsimp [triEdges]; rcases hm with h | h | h <;> rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2] <;> simp
    · intro hm; apply hnot
      dsimp [triDirEdges] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      dsimp [triEdges]; rcases hm with h | h | h <;> rw [mkEdge_symm, (Prod.mk.inj h).1, (Prod.mk.inj h).2] <;> simp [mkEdge_symm]
  -- dirEdgesOf tris'
  have hdir_eq : ∀ e : Fin n × Fin n, e ∈ dirEdgesOf tris' ↔
      (e ∈ dirEdgesOf D.tris ∧ e ≠ (c, a) ∧ e ≠ (a, c)) ∨ e = (b, d) ∨ e = (d, b) := by
    intro e
    constructor
    · intro he
      obtain ⟨t, ht, het⟩ := Finset.mem_biUnion.mp he
      rcases Finset.mem_union.mp ht with hb | hn
      · left
        have htD := ((hmem_base t).mp hb).1
        refine ⟨Finset.mem_biUnion.mpr ⟨t, htD, het⟩, ?_, ?_⟩
        · intro h; subst h; exact hbase_no_old t hb (c, a) (by simp) het
        · intro h; subst h; exact hbase_no_old t hb (a, c) (by simp) het
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hn
        rcases hn with rfl | rfl
        · rw [hdir1'] at het; simp only [Finset.mem_insert, Finset.mem_singleton] at het
          rcases het with rfl | rfl | rfl
          · left; exact ⟨Finset.mem_biUnion.mpr ⟨t₁, ht₁, by rw [hdir1]; simp⟩,
              fun h => hne_ac (Prod.mk.inj h).1, fun h => hne_bc (Prod.mk.inj h).2⟩
          · right; left; rfl
          · left; exact ⟨Finset.mem_biUnion.mpr ⟨t₂, ht₂, by rw [hdir2]; simp⟩,
              fun h => hne_cd (Prod.mk.inj h).1.symm, fun h => hne_da (Prod.mk.inj h).1⟩
        · rw [hdir2'] at het; simp only [Finset.mem_insert, Finset.mem_singleton] at het
          rcases het with rfl | rfl | rfl
          · left; exact ⟨Finset.mem_biUnion.mpr ⟨t₁, ht₁, by rw [hdir1]; simp⟩,
              fun h => hne_bc (Prod.mk.inj h).1, fun h => hne_ab (Prod.mk.inj h).1.symm⟩
          · left; exact ⟨Finset.mem_biUnion.mpr ⟨t₂, ht₂, by rw [hdir2]; simp⟩,
              fun h => hne_da (Prod.mk.inj h).2, fun h => hne_ac (Prod.mk.inj h).1.symm⟩
          · right; right; rfl
    · rintro (⟨heD, hnca, hnac⟩ | rfl | rfl)
      · obtain ⟨t, htD, het⟩ := Finset.mem_biUnion.mp heD
        by_cases ht1 : t = t₁
        · subst ht1; rw [hdir1] at het; simp only [Finset.mem_insert, Finset.mem_singleton] at het
          rcases het with rfl | rfl | rfl
          · exact Finset.mem_biUnion.mpr ⟨t₁', Finset.mem_union_right _ (by simp), by rw [hdir1']; simp⟩
          · exact Finset.mem_biUnion.mpr ⟨t₂', Finset.mem_union_right _ (by simp), by rw [hdir2']; simp⟩
          · exact (hnca rfl).elim
        · by_cases ht2 : t = t₂
          · subst ht2; rw [hdir2] at het; simp only [Finset.mem_insert, Finset.mem_singleton] at het
            rcases het with rfl | rfl | rfl
            · exact (hnac rfl).elim
            · exact Finset.mem_biUnion.mpr ⟨t₂', Finset.mem_union_right _ (by simp), by rw [hdir2']; simp⟩
            · exact Finset.mem_biUnion.mpr ⟨t₁', Finset.mem_union_right _ (by simp), by rw [hdir1']; simp⟩
          · exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_union_left _ ((hmem_base t).mpr ⟨htD, ht1, ht2⟩), het⟩
      · exact Finset.mem_biUnion.mpr ⟨t₁', Finset.mem_union_right _ (by simp), by rw [hdir1']; simp⟩
      · exact Finset.mem_biUnion.mpr ⟨t₂', Finset.mem_union_right _ (by simp), by rw [hdir2']; simp⟩
  have hhull_eq : hullDirEdges tris' = hullDirEdges D.tris := by
    ext e
    rw [hullDirEdges, hullDirEdges, Finset.mem_filter, Finset.mem_filter, hdir_eq, hdir_eq]
    have hca_mem : (c, a) ∈ dirEdgesOf D.tris := Finset.mem_biUnion.mpr ⟨t₁, ht₁, by rw [hdir1]; simp⟩
    have hac_mem : (a, c) ∈ dirEdgesOf D.tris := Finset.mem_biUnion.mpr ⟨t₂, ht₂, by rw [hdir2]; simp⟩
    constructor
    · rintro ⟨(⟨he, h1, h2⟩ | rfl | rfl), hnot⟩
      · refine ⟨he, fun hopp => hnot (Or.inl ⟨hopp, ?_, ?_⟩)⟩
        · intro h; exact h2 (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
        · intro h; exact h1 (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
      · exact (hnot (Or.inr (Or.inr rfl))).elim
      · exact (hnot (Or.inr (Or.inl rfl))).elim
    · rintro ⟨he, hnot⟩
      have hnca : e ≠ (c, a) := fun h => hnot (h ▸ hac_mem)
      have hnac : e ≠ (a, c) := fun h => hnot (h ▸ hca_mem)
      refine ⟨Or.inl ⟨he, hnca, hnac⟩, ?_⟩
      rintro (⟨hopp, _, _⟩ | hbd | hdb)
      · exact hnot hopp
      · have he_db : e = (d, b) := Prod.ext (Prod.mk.inj hbd).2 (Prod.mk.inj hbd).1
        rw [he_db] at he
        obtain ⟨t, htD, het⟩ := Finset.mem_biUnion.mp he
        have : mkEdge b d ∈ edgesOf D.tris := by
          refine Finset.mem_biUnion.mpr ⟨t, htD, ?_⟩
          dsimp [triDirEdges] at het; simp only [Finset.mem_insert, Finset.mem_singleton] at het
          dsimp [triEdges]; rcases het with h | h | h <;> rw [mkEdge_symm, (Prod.mk.inj h).1, (Prod.mk.inj h).2] <;> simp [mkEdge_symm]
        exact hbd_not_edge this
      · have he_bd : e = (b, d) := Prod.ext (Prod.mk.inj hdb).2 (Prod.mk.inj hdb).1
        rw [he_bd] at he
        obtain ⟨t, htD, het⟩ := Finset.mem_biUnion.mp he
        have : mkEdge b d ∈ edgesOf D.tris := by
          refine Finset.mem_biUnion.mpr ⟨t, htD, ?_⟩
          dsimp [triDirEdges] at het; simp only [Finset.mem_insert, Finset.mem_singleton] at het
          dsimp [triEdges]; rcases het with h | h | h <;> rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2] <;> simp
        exact hbd_not_edge this
  -- edgesOf tris' = (edgesOf D.tris).erase (mkEdge a c) ∪ {mkEdge b d}
  have hedges_eq : edgesOf tris' = (edgesOf D.tris).erase (mkEdge a c) ∪ {mkEdge b d} := by
    have hedge_iff_dir : ∀ (T : Finset (Fin n × Fin n × Fin n)) (e : Fin n × Fin n),
        e ∈ edgesOf T ↔ ∃ p ∈ dirEdgesOf T, e = mkEdge p.1 p.2 := by
      intro T e; constructor
      · intro he; obtain ⟨t, ht, het⟩ := Finset.mem_biUnion.mp he
        dsimp [triEdges] at het; simp only [Finset.mem_insert, Finset.mem_singleton] at het
        rcases het with rfl | rfl | rfl
        · exact ⟨(t.1, t.2.1), Finset.mem_biUnion.mpr ⟨t, ht, by dsimp [triDirEdges]; simp⟩, rfl⟩
        · exact ⟨(t.2.1, t.2.2), Finset.mem_biUnion.mpr ⟨t, ht, by dsimp [triDirEdges]; simp⟩, rfl⟩
        · exact ⟨(t.2.2, t.1), Finset.mem_biUnion.mpr ⟨t, ht, by dsimp [triDirEdges]; simp⟩, rfl⟩
      · rintro ⟨p, hp, rfl⟩; obtain ⟨t, ht, hpt⟩ := Finset.mem_biUnion.mp hp
        refine Finset.mem_biUnion.mpr ⟨t, ht, ?_⟩
        dsimp [triDirEdges] at hpt; simp only [Finset.mem_insert, Finset.mem_singleton] at hpt
        dsimp [triEdges]; rcases hpt with h | h | h <;> rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2] <;> simp
    ext e
    rw [hedge_iff_dir, Finset.mem_union, Finset.mem_erase, Finset.mem_singleton, hedge_iff_dir]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [hdir_eq] at hp
      rcases hp with ⟨hpD, hnca, hnac⟩ | rfl | rfl
      · left; refine ⟨?_, ⟨p, hpD, rfl⟩⟩
        intro heq; rw [mkEdge_eq_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hnac (Prod.ext h1 h2)
        · exact hnca (Prod.ext h1 h2)
      · right; rfl
      · right; exact mkEdge_symm _ _
    · rintro (⟨hne, p, hpD, rfl⟩ | rfl)
      · refine ⟨p, (hdir_eq p).mpr (Or.inl ⟨hpD, ?_, ?_⟩), rfl⟩
        · intro h; apply hne; rw [h, mkEdge_symm]
        · intro h; apply hne; rw [h]
      · exact ⟨(b, d), (hdir_eq (b, d)).mpr (Or.inr (Or.inl rfl)), rfl⟩
  -- Quad closed union identity: triClosed t₁ ∪ triClosed t₂ = triClosed t₁' ∪ triClosed t₂'
  have hquad_cl : ∀ x : ℝ × ℝ, (x ∈ triClosed Q t₁ ∨ x ∈ triClosed Q t₂) ↔
      (x ∈ triClosed Q t₁' ∨ x ∈ triClosed Q t₂') := by
    intro x
    have h1 : ∀ y, y ∈ triClosed Q t₁ ↔ 0 ≤ orient (Q a) (Q b) y ∧ 0 ≤ orient (Q b) (Q c) y ∧ 0 ≤ orient (Q c) (Q a) y := fun y => by
      rw [heq₁, triClosed_mkTri]; simp only [Set.mem_ofPred_eq]
      have e1 : orient y (Q b) (Q c) = orient (Q b) (Q c) y := orient_cyc _ _ _
      have e2 : orient (Q a) y (Q c) = orient (Q c) (Q a) y := by dsimp [orient]; ring
      rw [e1, e2]; tauto
    have h2 : ∀ y, y ∈ triClosed Q t₂ ↔ 0 ≤ orient (Q a) (Q c) y ∧ 0 ≤ orient (Q c) (Q d) y ∧ 0 ≤ orient (Q d) (Q a) y := fun y => by
      rw [heq₂, triClosed_mkTri]; simp only [Set.mem_ofPred_eq]
      have e1 : orient y (Q c) (Q d) = orient (Q c) (Q d) y := orient_cyc _ _ _
      have e2 : orient (Q a) y (Q d) = orient (Q d) (Q a) y := by dsimp [orient]; ring
      rw [e1, e2]; tauto
    have h1' : ∀ y, y ∈ triClosed Q t₁' ↔ 0 ≤ orient (Q a) (Q b) y ∧ 0 ≤ orient (Q b) (Q d) y ∧ 0 ≤ orient (Q d) (Q a) y := fun y => by
      dsimp [t₁']; rw [triClosed_mkTri]; simp only [Set.mem_ofPred_eq]
      have e1 : orient y (Q b) (Q d) = orient (Q b) (Q d) y := orient_cyc _ _ _
      have e2 : orient (Q a) y (Q d) = orient (Q d) (Q a) y := by dsimp [orient]; ring
      rw [e1, e2]; tauto
    have h2' : ∀ y, y ∈ triClosed Q t₂' ↔ 0 ≤ orient (Q b) (Q c) y ∧ 0 ≤ orient (Q c) (Q d) y ∧ 0 ≤ orient (Q d) (Q b) y := fun y => by
      dsimp [t₂']; rw [triClosed_mkTri]; simp only [Set.mem_ofPred_eq]
      have e1 : orient y (Q c) (Q d) = orient (Q c) (Q d) y := orient_cyc _ _ _
      have e2 : orient (Q b) y (Q d) = orient (Q d) (Q b) y := by dsimp [orient]; ring
      rw [e1, e2]; tauto
    -- Any point in triClosed Q t₁ satisfies 0 ≤ orient c d x and 0 ≤ orient d a x (since t₁ ⊆ conv{a,b,c} and 0 ≤ orient c d {a,b,c})
    have hbd_cd : ∀ y, y ∈ triClosed Q t₁ → 0 ≤ orient (Q c) (Q d) y ∧ 0 ≤ orient (Q d) (Q a) y := by
      intro y hy; rw [h1] at hy
      have hsum := orient_bary_sum (Q a) (Q b) (Q c) y
      have hcram := orient_cramer (Q a) (Q b) (Q c) y
      have o1 : 0 ≤ orient y (Q b) (Q c) := by rw [orient_cyc]; exact hy.2.1
      have o2 : 0 ≤ orient (Q a) y (Q c) := by have h' : orient (Q a) y (Q c) = orient (Q c) (Q a) y := by dsimp [orient]; ring
                                               linarith [hy.2.2]
      have o3 : 0 ≤ orient (Q a) (Q b) y := hy.1
      have hcd_id : orient (Q a) (Q b) (Q c) * orient (Q c) (Q d) y =
          orient y (Q b) (Q c) * orient (Q c) (Q d) (Q a) +
          orient (Q a) y (Q c) * orient (Q c) (Q d) (Q b) := by dsimp [orient]; ring
      have hda_id : orient (Q a) (Q b) (Q c) * orient (Q d) (Q a) y =
          orient (Q a) y (Q c) * orient (Q d) (Q a) (Q b) +
          orient (Q a) (Q b) y * orient (Q d) (Q a) (Q c) := by dsimp [orient]; ring
      have e1 : orient (Q c) (Q d) (Q a) = orient (Q a) (Q c) (Q d) := by dsimp [orient]; ring
      have e2 : orient (Q c) (Q d) (Q b) = orient (Q b) (Q c) (Q d) := by dsimp [orient]; ring
      have e3 : orient (Q d) (Q a) (Q b) = orient (Q a) (Q b) (Q d) := by dsimp [orient]; ring
      have e4 : orient (Q d) (Q a) (Q c) = orient (Q a) (Q c) (Q d) := by dsimp [orient]; ring
      exact ⟨by nlinarith only [hcd_id, habc, o1, o2, hacd, hbcd, e1, e2],
             by nlinarith only [hda_id, habc, o2, o3, habd, hacd, e3, e4]⟩
    have hbd_ab : ∀ y, y ∈ triClosed Q t₂ → 0 ≤ orient (Q a) (Q b) y ∧ 0 ≤ orient (Q b) (Q c) y := by
      intro y hy; rw [h2] at hy
      have o1 : 0 ≤ orient y (Q c) (Q d) := by rw [orient_cyc]; exact hy.2.1
      have o2 : 0 ≤ orient (Q a) y (Q d) := by have h' : orient (Q a) y (Q d) = orient (Q d) (Q a) y := by dsimp [orient]; ring
                                               linarith [hy.2.2]
      have o3 : 0 ≤ orient (Q a) (Q c) y := hy.1
      have hab_id : orient (Q a) (Q c) (Q d) * orient (Q a) (Q b) y =
          orient (Q a) y (Q d) * orient (Q a) (Q b) (Q c) +
          orient (Q a) (Q c) y * orient (Q a) (Q b) (Q d) := by dsimp [orient]; ring
      have hbc_id : orient (Q a) (Q c) (Q d) * orient (Q b) (Q c) y =
          orient y (Q c) (Q d) * orient (Q b) (Q c) (Q a) +
          orient (Q a) (Q c) y * orient (Q b) (Q c) (Q d) := by dsimp [orient]; ring
      have e1 : orient (Q b) (Q c) (Q a) = orient (Q a) (Q b) (Q c) := by dsimp [orient]; ring
      exact ⟨by nlinarith only [hab_id, hacd, o2, o3, habc, habd],
             by nlinarith only [hbc_id, hacd, o1, o3, habc, hbcd, e1]⟩
    have hbd_bc' : ∀ y, y ∈ triClosed Q t₁' → 0 ≤ orient (Q b) (Q c) y ∧ 0 ≤ orient (Q c) (Q d) y := by
      intro y hy; rw [h1'] at hy
      have o1 : 0 ≤ orient y (Q b) (Q d) := by rw [orient_cyc]; exact hy.2.1
      have o2 : 0 ≤ orient (Q a) y (Q d) := by have h' : orient (Q a) y (Q d) = orient (Q d) (Q a) y := by dsimp [orient]; ring
                                               linarith [hy.2.2]
      have o3 : 0 ≤ orient (Q a) (Q b) y := hy.1
      have hbc_id : orient (Q a) (Q b) (Q d) * orient (Q b) (Q c) y =
          orient y (Q b) (Q d) * orient (Q b) (Q c) (Q a) +
          orient (Q a) (Q b) y * orient (Q b) (Q c) (Q d) := by dsimp [orient]; ring
      have hcd_id : orient (Q a) (Q b) (Q d) * orient (Q c) (Q d) y =
          orient y (Q b) (Q d) * orient (Q c) (Q d) (Q a) +
          orient (Q a) y (Q d) * orient (Q c) (Q d) (Q b) := by dsimp [orient]; ring
      have e1 : orient (Q b) (Q c) (Q a) = orient (Q a) (Q b) (Q c) := by dsimp [orient]; ring
      have e2 : orient (Q c) (Q d) (Q a) = orient (Q a) (Q c) (Q d) := by dsimp [orient]; ring
      have e3 : orient (Q c) (Q d) (Q b) = orient (Q b) (Q c) (Q d) := by dsimp [orient]; ring
      exact ⟨by nlinarith only [hbc_id, habd, o1, o3, habc, hbcd, e1],
             by nlinarith only [hcd_id, habd, o1, o2, hacd, hbcd, e2, e3]⟩
    have hbd_da' : ∀ y, y ∈ triClosed Q t₂' → 0 ≤ orient (Q d) (Q a) y ∧ 0 ≤ orient (Q a) (Q b) y := by
      intro y hy; rw [h2'] at hy
      have o1 : 0 ≤ orient y (Q c) (Q d) := by rw [orient_cyc]; exact hy.2.1
      have o2 : 0 ≤ orient (Q b) y (Q d) := by have h' : orient (Q b) y (Q d) = orient (Q d) (Q b) y := by dsimp [orient]; ring
                                               linarith [hy.2.2]
      have o3 : 0 ≤ orient (Q b) (Q c) y := hy.1
      have hda_id : orient (Q b) (Q c) (Q d) * orient (Q d) (Q a) y =
          orient y (Q c) (Q d) * orient (Q d) (Q a) (Q b) +
          orient (Q b) y (Q d) * orient (Q d) (Q a) (Q c) := by dsimp [orient]; ring
      have hab_id : orient (Q b) (Q c) (Q d) * orient (Q a) (Q b) y =
          orient (Q b) y (Q d) * orient (Q a) (Q b) (Q c) +
          orient (Q b) (Q c) y * orient (Q a) (Q b) (Q d) := by dsimp [orient]; ring
      have e1 : orient (Q d) (Q a) (Q b) = orient (Q a) (Q b) (Q d) := by dsimp [orient]; ring
      have e2 : orient (Q d) (Q a) (Q c) = orient (Q a) (Q c) (Q d) := by dsimp [orient]; ring
      exact ⟨by nlinarith only [hda_id, hbcd, o1, o2, habd, hacd, e1, e2],
             by nlinarith only [hab_id, hbcd, o2, o3, habc, habd]⟩
    constructor
    · intro h
      have h4 : 0 ≤ orient (Q a) (Q b) x ∧ 0 ≤ orient (Q b) (Q c) x ∧
          0 ≤ orient (Q c) (Q d) x ∧ 0 ≤ orient (Q d) (Q a) x := by
        rcases h with hx | hx
        · have := hbd_cd x hx; rw [h1] at hx; exact ⟨hx.1, hx.2.1, this.1, this.2⟩
        · have := hbd_ab x hx; rw [h2] at hx; exact ⟨this.1, this.2, hx.2.1, hx.2.2⟩
      by_cases hbd : 0 ≤ orient (Q b) (Q d) x
      · left; exact (h1' x).mpr ⟨h4.1, hbd, h4.2.2.2⟩
      · right
        have h' : orient (Q d) (Q b) x = -orient (Q b) (Q d) x := by dsimp [orient]; ring
        exact (h2' x).mpr ⟨h4.2.1, h4.2.2.1, by linarith⟩
    · intro h
      have h4 : 0 ≤ orient (Q a) (Q b) x ∧ 0 ≤ orient (Q b) (Q c) x ∧
          0 ≤ orient (Q c) (Q d) x ∧ 0 ≤ orient (Q d) (Q a) x := by
        rcases h with hx | hx
        · have := hbd_bc' x hx; rw [h1'] at hx; exact ⟨hx.1, this.1, this.2, hx.2.2⟩
        · have := hbd_da' x hx; rw [h2'] at hx; exact ⟨this.2, hx.1, hx.2.1, this.1⟩
      by_cases hac : 0 ≤ orient (Q a) (Q c) x
      · right; exact (h2 x).mpr ⟨hac, h4.2.2.1, h4.2.2.2⟩
      · left
        have h' : orient (Q c) (Q a) x = -orient (Q a) (Q c) x := by dsimp [orient]; ring
        exact (h1 x).mpr ⟨h4.1, h4.2.1, by linarith⟩
  -- Build D' : ValidTri Q
  refine ⟨⟨tris', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, ht12_ne, ht1'_not, ht2'_not, ht12'_ne⟩
  · -- canon
    intro t ht
    rcases Finset.mem_union.mp ht with hb | hn
    · exact D.canon t ((hmem_base t).mp hb).1
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      rcases hn with rfl | rfl
      · exact mkTri_canon habd
      · exact mkTri_canon hbcd
  · -- cover
    intro x hx
    obtain ⟨t, htD, hxt⟩ := D.cover x hx
    by_cases h1 : t = t₁
    · rcases (hquad_cl x).mp (Or.inl (h1 ▸ hxt)) with h | h
      · exact ⟨t₁', Finset.mem_union_right _ (by simp), h⟩
      · exact ⟨t₂', Finset.mem_union_right _ (by simp), h⟩
    · by_cases h2 : t = t₂
      · rcases (hquad_cl x).mp (Or.inr (h2 ▸ hxt)) with h | h
        · exact ⟨t₁', Finset.mem_union_right _ (by simp), h⟩
        · exact ⟨t₂', Finset.mem_union_right _ (by simp), h⟩
      · exact ⟨t, Finset.mem_union_left _ ((hmem_base t).mpr ⟨htD, h1, h2⟩), hxt⟩
  · -- disjoint_open
    have hopen_disj_base : ∀ t₃ ∈ base, ∀ x,
        (x ∈ triOpen Q t₁' ∨ x ∈ triOpen Q t₂') → x ∉ triOpen Q t₃ := by
      intro t₃ ht₃ x hx hx3
      obtain ⟨ht3D, ht3_ne1, ht3_ne2⟩ := (hmem_base t₃).mp ht₃
      -- x is in triClosed t₁' ∪ triClosed t₂' = triClosed t₁ ∪ triClosed t₂, and actually in open quad
      have hquad_open : 0 < orient (Q a) (Q b) x ∧ 0 < orient (Q b) (Q c) x ∧
          0 < orient (Q c) (Q d) x ∧ 0 < orient (Q d) (Q a) x := by
        rcases hx with h | h
        · dsimp [t₁'] at h; rw [triOpen_mkTri] at h
          have o1 : 0 < orient x (Q b) (Q d) := h.1
          have o2 : 0 < orient (Q a) x (Q d) := h.2.1
          have o3 : 0 < orient (Q a) (Q b) x := h.2.2
          have hbc_id : orient (Q a) (Q b) (Q d) * orient (Q b) (Q c) x =
              orient x (Q b) (Q d) * orient (Q b) (Q c) (Q a) +
              orient (Q a) (Q b) x * orient (Q b) (Q c) (Q d) := by dsimp [orient]; ring
          have hcd_id : orient (Q a) (Q b) (Q d) * orient (Q c) (Q d) x =
              orient x (Q b) (Q d) * orient (Q c) (Q d) (Q a) +
              orient (Q a) x (Q d) * orient (Q c) (Q d) (Q b) := by dsimp [orient]; ring
          have e1 : orient (Q b) (Q c) (Q a) = orient (Q a) (Q b) (Q c) := by dsimp [orient]; ring
          have e2 : orient (Q c) (Q d) (Q a) = orient (Q a) (Q c) (Q d) := by dsimp [orient]; ring
          have e3 : orient (Q c) (Q d) (Q b) = orient (Q b) (Q c) (Q d) := by dsimp [orient]; ring
          have e4 : orient (Q d) (Q a) x = orient (Q a) x (Q d) := by dsimp [orient]; ring
          exact ⟨o3, by nlinarith only [hbc_id, habd, o1, o3, habc, hbcd, e1],
                 by nlinarith only [hcd_id, habd, o1, o2, hacd, hbcd, e2, e3], by linarith⟩
        · dsimp [t₂'] at h; rw [triOpen_mkTri] at h
          have o1 : 0 < orient x (Q c) (Q d) := h.1
          have o2 : 0 < orient (Q b) x (Q d) := h.2.1
          have o3 : 0 < orient (Q b) (Q c) x := h.2.2
          have hda_id : orient (Q b) (Q c) (Q d) * orient (Q d) (Q a) x =
              orient x (Q c) (Q d) * orient (Q d) (Q a) (Q b) +
              orient (Q b) x (Q d) * orient (Q d) (Q a) (Q c) := by dsimp [orient]; ring
          have hab_id : orient (Q b) (Q c) (Q d) * orient (Q a) (Q b) x =
              orient (Q b) x (Q d) * orient (Q a) (Q b) (Q c) +
              orient (Q b) (Q c) x * orient (Q a) (Q b) (Q d) := by dsimp [orient]; ring
          have e1 : orient (Q d) (Q a) (Q b) = orient (Q a) (Q b) (Q d) := by dsimp [orient]; ring
          have e2 : orient (Q d) (Q a) (Q c) = orient (Q a) (Q c) (Q d) := by dsimp [orient]; ring
          have e3 : orient (Q c) (Q d) x = orient x (Q c) (Q d) := by dsimp [orient]; ring
          exact ⟨by nlinarith only [hab_id, hbcd, o2, o3, habc, habd], o3,
                 by linarith, by nlinarith only [hda_id, hbcd, o1, o2, habd, hacd, e1, e2]⟩
      -- Move x slightly toward Q d so orient (Q a) (Q c) y ≠ 0 while staying in quadOpen ∩ triOpen Q t₃
      let Y : ℝ → ℝ × ℝ := fun ε => ((1 - ε) * x.1 + ε * (Q d).1, (1 - ε) * x.2 + ε * (Q d).2)
      have hcont_Y : ∀ u v : ℝ × ℝ, Continuous (fun ε => orient u v (Y ε)) := fun u v => by
        dsimp [orient, Y]; fun_prop
      rw [triOpen_iff_edges] at hx3
      have hev := (((hcont_Y (Q a) (Q b)).continuousAt (x := (0 : ℝ)) |>.eventually (by simpa [Y] using lt_mem_nhds hquad_open.1)).and
        (((hcont_Y (Q b) (Q c)).continuousAt (x := (0 : ℝ)) |>.eventually (by simpa [Y] using lt_mem_nhds hquad_open.2.1)).and
        (((hcont_Y (Q c) (Q d)).continuousAt (x := (0 : ℝ)) |>.eventually (by simpa [Y] using lt_mem_nhds hquad_open.2.2.1)).and
        (((hcont_Y (Q d) (Q a)).continuousAt (x := (0 : ℝ)) |>.eventually (by simpa [Y] using lt_mem_nhds hquad_open.2.2.2)).and
        (((hcont_Y (Q t₃.1) (Q t₃.2.1)).continuousAt (x := (0 : ℝ)) |>.eventually (by simpa [Y] using lt_mem_nhds hx3.1)).and
        (((hcont_Y (Q t₃.2.1) (Q t₃.2.2)).continuousAt (x := (0 : ℝ)) |>.eventually (by simpa [Y] using lt_mem_nhds hx3.2.1)).and
        ((hcont_Y (Q t₃.2.2) (Q t₃.1)).continuousAt (x := (0 : ℝ)) |>.eventually (by simpa [Y] using lt_mem_nhds hx3.2.2))))))))
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨r, hr, hball⟩ := hev
      -- Pick ε ∈ (0, r) with orient (Q a) (Q c) (Y ε) ≠ 0
      -- Note: orient (Q a) (Q c) (Y ε) = (1 - ε) * orient a c x + ε * orient a c d; since orient a c d > 0, it can vanish at most once!
      have hbad : {ε : ℝ | orient (Q a) (Q c) (Y ε) = 0}.Subsingleton := by
        intro ε₁ h1 ε₂ h2
        simp only [Set.mem_ofPred_eq] at h1 h2
        have h1' : (1 - ε₁) * orient (Q a) (Q c) x + ε₁ * orient (Q a) (Q c) (Q d) = 0 := by
          simpa [Y, orient_convex_right] using h1
        have h2' : (1 - ε₂) * orient (Q a) (Q c) x + ε₂ * orient (Q a) (Q c) (Q d) = 0 := by
          simpa [Y, orient_convex_right] using h2
        by_contra hne
        have hdiff : (ε₁ - ε₂) * (orient (Q a) (Q c) (Q d) - orient (Q a) (Q c) x) = 0 := by
          linear_combination h1' - h2'
        have heq := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)
        have : orient (Q a) (Q c) (Q d) = 0 := by linear_combination h1' + (1 - ε₁) * heq
        linarith
      obtain ⟨ε, ⟨hε0, hεr⟩, hε_ne⟩ := ((Set.Ioo_infinite hr).sdiff hbad.finite).nonempty
      have hdist : dist ε 0 < r := by rw [Real.dist_eq, sub_zero, abs_of_pos hε0]; exact hεr
      obtain ⟨hab', hbc', hcd', hda', ht31, ht32, ht33⟩ := hball hdist
      have hY3 : Y ε ∈ triOpen Q t₃ := triOpen_iff_edges.mpr ⟨ht31, ht32, ht33⟩
      rcases lt_or_gt_of_ne (show orient (Q a) (Q c) (Y ε) ≠ 0 from hε_ne) with hlt | hgt
      · have hY1 : Y ε ∈ triOpen Q t₁ := by
          rw [heq₁, triOpen_mkTri]
          exact ⟨by rw [orient_cyc]; exact hbc',
                 by have h1 : orient (Q a) (Y ε) (Q c) = -orient (Q a) (Q c) (Y ε) := by dsimp [orient]; ring
                    linarith, hab'⟩
        exact Set.disjoint_left.mp (D.disjoint_open t₁ ht₁ t₃ ht3D ht3_ne1.symm) hY1 hY3
      · have hY2 : Y ε ∈ triOpen Q t₂ := by
          rw [heq₂, triOpen_mkTri]
          exact ⟨by rw [orient_cyc]; exact hcd',
                 by have h1 : orient (Q a) (Y ε) (Q d) = orient (Q d) (Q a) (Y ε) := by dsimp [orient]; ring
                    linarith, hgt⟩
        exact Set.disjoint_left.mp (D.disjoint_open t₂ ht₂ t₃ ht3D ht3_ne2.symm) hY2 hY3
    intro s₁ hs₁ s₂ hs₂ hne
    rw [Set.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_union.mp hs₁ with hb1 | hn1 <;> rcases Finset.mem_union.mp hs₂ with hb2 | hn2
    · exact Set.disjoint_left.mp (D.disjoint_open s₁ ((hmem_base s₁).mp hb1).1 s₂ ((hmem_base s₂).mp hb2).1 hne) hx1 hx2
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hn2
      rcases hn2 with rfl | rfl
      · exact hopen_disj_base s₁ hb1 x (Or.inl hx2) hx1
      · exact hopen_disj_base s₁ hb1 x (Or.inr hx2) hx1
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hn1
      rcases hn1 with rfl | rfl
      · exact hopen_disj_base s₂ hb2 x (Or.inl hx1) hx2
      · exact hopen_disj_base s₂ hb2 x (Or.inr hx1) hx2
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hn1 hn2
      rcases hn1 with rfl | rfl <;> rcases hn2 with rfl | rfl
      · exact hne rfl
      · dsimp [t₁', t₂'] at hx1 hx2; rw [triOpen_mkTri] at hx1 hx2
        have h1 : 0 < orient x (Q b) (Q d) := hx1.1
        have h2 : 0 < orient (Q b) x (Q d) := hx2.2.1
        have : orient (Q b) x (Q d) = -orient x (Q b) (Q d) := by dsimp [orient]; ring
        linarith
      · dsimp [t₁', t₂'] at hx1 hx2; rw [triOpen_mkTri] at hx1 hx2
        have h1 : 0 < orient x (Q b) (Q d) := hx2.1
        have h2 : 0 < orient (Q b) x (Q d) := hx1.2.1
        have : orient (Q b) x (Q d) = -orient x (Q b) (Q d) := by dsimp [orient]; ring
        linarith
      · exact hne rfl
  · -- no_interior_pt
    intro t ht v hv
    rcases Finset.mem_union.mp ht with hb | hn
    · exact D.no_interior_pt t ((hmem_base t).mp hb).1 v hv
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      rcases hn with rfl | rfl
      · have hv4 : v = a ∨ v = b ∨ v = c ∨ v = d := by
          rcases (hquad_cl (Q v)).mpr (Or.inl hv) with h1 | h2
          · have hm := D.no_interior_pt t₁ ht₁ v h1
            rw [heq₁] at hm; dsimp [mkTri] at hm; split_ifs at hm <;> tauto
          · have hm := D.no_interior_pt t₂ ht₂ v h2
            rw [heq₂] at hm; dsimp [mkTri] at hm; split_ifs at hm <;> tauto
        have hv_ne_c : v ≠ c := by
          intro hc; rw [hc] at hv; dsimp [t₁'] at hv; rw [triClosed_mkTri] at hv
          have : orient (Q c) (Q b) (Q d) = -orient (Q b) (Q c) (Q d) := by dsimp [orient]; ring
          linarith [hv.1]
        exact mkTri_mem_verts (by rcases hv4 with rfl | rfl | rfl | rfl; exacts [Or.inl rfl, Or.inr (Or.inl rfl), (hv_ne_c rfl).elim, Or.inr (Or.inr rfl)])
      · have hv4 : v = a ∨ v = b ∨ v = c ∨ v = d := by
          rcases (hquad_cl (Q v)).mpr (Or.inr hv) with h1 | h2
          · have hm := D.no_interior_pt t₁ ht₁ v h1
            rw [heq₁] at hm; dsimp [mkTri] at hm; split_ifs at hm <;> tauto
          · have hm := D.no_interior_pt t₂ ht₂ v h2
            rw [heq₂] at hm; dsimp [mkTri] at hm; split_ifs at hm <;> tauto
        have hv_ne_a : v ≠ a := by
          intro ha; rw [ha] at hv; dsimp [t₂'] at hv; rw [triClosed_mkTri] at hv
          have : orient (Q b) (Q a) (Q d) = -orient (Q a) (Q b) (Q d) := by dsimp [orient]; ring
          linarith [hv.2.1]
        exact mkTri_mem_verts (by rcases hv4 with rfl | rfl | rfl | rfl; exacts [(hv_ne_a rfl).elim, Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)])
  · -- edge_unique
    intro e s₁ hs₁ s₂ hs₂ he₁ he₂
    rcases Finset.mem_union.mp hs₁ with hb1 | hn1 <;> rcases Finset.mem_union.mp hs₂ with hb2 | hn2
    · exact D.edge_unique e s₁ ((hmem_base s₁).mp hb1).1 s₂ ((hmem_base s₂).mp hb2).1 he₁ he₂
    · exfalso; simp only [Finset.mem_insert, Finset.mem_singleton] at hn2
      rcases hn2 with rfl | rfl
      · rw [hdir1'] at he₂; simp only [Finset.mem_insert, Finset.mem_singleton] at he₂
        rcases he₂ with rfl | rfl | rfl
        · exact hbase_no_old s₁ hb1 (a, b) (by simp) he₁
        · exact (hbase_no_bd s₁ hb1).1 he₁
        · exact hbase_no_old s₁ hb1 (d, a) (by simp) he₁
      · rw [hdir2'] at he₂; simp only [Finset.mem_insert, Finset.mem_singleton] at he₂
        rcases he₂ with rfl | rfl | rfl
        · exact hbase_no_old s₁ hb1 (b, c) (by simp) he₁
        · exact hbase_no_old s₁ hb1 (c, d) (by simp) he₁
        · exact (hbase_no_bd s₁ hb1).2 he₁
    · exfalso; simp only [Finset.mem_insert, Finset.mem_singleton] at hn1
      rcases hn1 with rfl | rfl
      · rw [hdir1'] at he₁; simp only [Finset.mem_insert, Finset.mem_singleton] at he₁
        rcases he₁ with rfl | rfl | rfl
        · exact hbase_no_old s₂ hb2 (a, b) (by simp) he₂
        · exact (hbase_no_bd s₂ hb2).1 he₂
        · exact hbase_no_old s₂ hb2 (d, a) (by simp) he₂
      · rw [hdir2'] at he₁; simp only [Finset.mem_insert, Finset.mem_singleton] at he₁
        rcases he₁ with rfl | rfl | rfl
        · exact hbase_no_old s₂ hb2 (b, c) (by simp) he₂
        · exact hbase_no_old s₂ hb2 (c, d) (by simp) he₂
        · exact (hbase_no_bd s₂ hb2).2 he₂
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hn1 hn2
      rcases hn1 with rfl | rfl <;> rcases hn2 with rfl | rfl
      · rfl
      · exfalso; rw [hdir1'] at he₁; rw [hdir2'] at he₂
        simp only [Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
        rcases he₁ with rfl | rfl | rfl <;> rcases he₂ with h | h | h <;> simp only [Prod.mk.injEq] at h
        · exact hne_ab h.1
        · exact hne_ac h.1
        · exact hne_da h.1.symm
        · exact hne_cd h.2.symm
        · exact hne_bc h.1
        · exact hne_bd h.1
        · exact hne_bd h.1.symm
        · exact hne_cd h.1.symm
        · exact hne_ab h.2
      · exfalso; rw [hdir2'] at he₁; rw [hdir1'] at he₂
        simp only [Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
        rcases he₁ with rfl | rfl | rfl <;> rcases he₂ with h | h | h <;> simp only [Prod.mk.injEq] at h
        · exact hne_ab h.1.symm
        · exact hne_cd h.2
        · exact hne_bd h.1
        · exact hne_ac h.1.symm
        · exact hne_bc h.1.symm
        · exact hne_cd h.1
        · exact hne_da h.1
        · exact hne_bd h.1.symm
        · exact hne_ab h.2.symm
      · rfl
  · -- euler
    have hcard_base : base.card + 2 = D.tris.card := by
      have hm2 : t₂ ∈ D.tris.erase t₁ := Finset.mem_erase.mpr ⟨ht12_ne.symm, ht₂⟩
      have h1 := Finset.card_erase_add_one ht₁
      have h2 := Finset.card_erase_add_one hm2
      dsimp [base]; omega
    have hdisj_t : Disjoint base {t₁', t₂'} := by
      rw [Finset.disjoint_right]
      intro t ht hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact ht1'_not ((hmem_base _).mp hm).1
      · exact ht2'_not ((hmem_base _).mp hm).1
    have hcard_tris : tris'.card = D.tris.card := by
      dsimp [tris']; rw [Finset.card_union_of_disjoint hdisj_t, Finset.card_pair ht12'_ne]
      omega
    have hac_mem : mkEdge a c ∈ edgesOf D.tris :=
      Finset.mem_biUnion.mpr ⟨t₁, ht₁, by rw [heq₁, triEdges_mkTri]; simp [mkEdge_symm]⟩
    have hcard_edges : (edgesOf tris').card = (edgesOf D.tris).card := by
      rw [hedges_eq, Finset.card_union_of_disjoint (by
        rw [Finset.disjoint_singleton_right]; intro hm; exact hbd_not_edge (Finset.mem_of_mem_erase hm)),
        Finset.card_singleton, Finset.card_erase_add_one hac_mem]
    rw [hcard_tris, hcard_edges]; exact D.euler
  · -- dual_conn
    have hadj_12' : dualAdj tris' t₁' t₂' ∧ dualAdj tris' t₂' t₁' :=
      ⟨⟨Finset.mem_union_right _ (by simp), Finset.mem_union_right _ (by simp), (b, d),
        by rw [hdir1']; simp, by rw [hdir2']; simp⟩,
       ⟨Finset.mem_union_right _ (by simp), Finset.mem_union_right _ (by simp), (d, b),
        by rw [hdir2']; simp, by rw [hdir1']; simp⟩⟩
    -- Map any t ∈ D.tris to a representative in tris' (t₁, t₂ ↦ t₁', others ↦ t)
    let rep : Fin n × Fin n × Fin n → Fin n × Fin n × Fin n :=
      fun t => if t = t₁ ∨ t = t₂ then t₁' else t
    have hstep : ∀ x y, dualAdj D.tris x y → Relation.ReflTransGen (dualAdj tris') (rep x) (rep y) := by
      intro x y ⟨hx, hy, e, he1, he2⟩
      by_cases hx12 : x = t₁ ∨ x = t₂ <;> by_cases hy12 : y = t₁ ∨ y = t₂
      · simp only [rep, hx12, hy12, ↓reduceIte]; exact Relation.ReflTransGen.refl
      · have hyb : y ∈ base := (hmem_base y).mpr ⟨hy, fun h => hy12 (Or.inl h), fun h => hy12 (Or.inr h)⟩
        have hrepx : rep x = t₁' := by simp [rep, hx12]
        have hrepy : rep y = y := by simp [rep, hy12]
        rw [hrepx, hrepy]
        rcases hx12 with rfl | rfl
        · rw [hdir1] at he1; simp only [Finset.mem_insert, Finset.mem_singleton] at he1
          rcases he1 with rfl | rfl | rfl
          · exact Relation.ReflTransGen.single ⟨Finset.mem_union_right _ (by simp),
              Finset.mem_union_left _ hyb, (a, b), by rw [hdir1']; simp, he2⟩
          · exact Relation.ReflTransGen.head hadj_12'.1 (Relation.ReflTransGen.single
              ⟨Finset.mem_union_right _ (by simp), Finset.mem_union_left _ hyb, (b, c),
               by rw [hdir2']; simp, he2⟩)
          · exact (hbase_no_old y hyb (a, c) (by simp) he2).elim
        · rw [hdir2] at he1; simp only [Finset.mem_insert, Finset.mem_singleton] at he1
          rcases he1 with rfl | rfl | rfl
          · exact (hbase_no_old y hyb (c, a) (by simp) he2).elim
          · exact Relation.ReflTransGen.head hadj_12'.1 (Relation.ReflTransGen.single
              ⟨Finset.mem_union_right _ (by simp), Finset.mem_union_left _ hyb, (c, d),
               by rw [hdir2']; simp, he2⟩)
          · exact Relation.ReflTransGen.single ⟨Finset.mem_union_right _ (by simp),
              Finset.mem_union_left _ hyb, (d, a), by rw [hdir1']; simp, he2⟩
      · have hxb : x ∈ base := (hmem_base x).mpr ⟨hx, fun h => hx12 (Or.inl h), fun h => hx12 (Or.inr h)⟩
        have hrepx : rep x = x := by simp [rep, hx12]
        have hrepy : rep y = t₁' := by simp [rep, hy12]
        rw [hrepx, hrepy]
        rcases hy12 with rfl | rfl
        · rw [hdir1] at he2; simp only [Finset.mem_insert, Finset.mem_singleton] at he2
          rcases he2 with h | h | h
          · have he_eq : e = (b, a) := Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
            rw [he_eq] at he1
            exact Relation.ReflTransGen.single ⟨Finset.mem_union_left _ hxb,
              Finset.mem_union_right _ (by simp), (b, a), he1, by rw [hdir1']; simp⟩
          · have he_eq : e = (c, b) := Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
            rw [he_eq] at he1
            exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single
              ⟨Finset.mem_union_left _ hxb, Finset.mem_union_right _ (by simp), (c, b),
               he1, by rw [hdir2']; simp⟩) hadj_12'.2
          · have he_eq : e = (a, c) := Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
            exact (hbase_no_old x hxb (a, c) (by simp) (he_eq ▸ he1)).elim
        · rw [hdir2] at he2; simp only [Finset.mem_insert, Finset.mem_singleton] at he2
          rcases he2 with h | h | h
          · have he_eq : e = (c, a) := Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
            exact (hbase_no_old x hxb (c, a) (by simp) (he_eq ▸ he1)).elim
          · have he_eq : e = (d, c) := Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
            rw [he_eq] at he1
            exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single
              ⟨Finset.mem_union_left _ hxb, Finset.mem_union_right _ (by simp), (d, c),
               he1, by rw [hdir2']; simp⟩) hadj_12'.2
          · have he_eq : e = (a, d) := Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
            rw [he_eq] at he1
            exact Relation.ReflTransGen.single ⟨Finset.mem_union_left _ hxb,
              Finset.mem_union_right _ (by simp), (a, d), he1, by rw [hdir1']; simp⟩
      · have hxb : x ∈ base := (hmem_base x).mpr ⟨hx, fun h => hx12 (Or.inl h), fun h => hx12 (Or.inr h)⟩
        have hyb : y ∈ base := (hmem_base y).mpr ⟨hy, fun h => hy12 (Or.inl h), fun h => hy12 (Or.inr h)⟩
        simp only [rep, hx12, hy12, ↓reduceIte]
        exact Relation.ReflTransGen.single ⟨Finset.mem_union_left _ hxb, Finset.mem_union_left _ hyb, e, he1, he2⟩
    have hpath_rep : ∀ x ∈ D.tris, ∀ y ∈ D.tris,
        Relation.ReflTransGen (dualAdj tris') (rep x) (rep y) := by
      intro x hx y hy
      have hpath := D.dual_conn x hx y hy
      clear hx hy
      induction hpath with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hadj ih => exact ih.trans (hstep _ _ hadj)
    intro s₁ hs₁ s₂ hs₂
    have hlift : ∀ s ∈ tris', ∃ x ∈ D.tris,
        Relation.ReflTransGen (dualAdj tris') s (rep x) ∧
        Relation.ReflTransGen (dualAdj tris') (rep x) s := by
      intro s hs
      rcases Finset.mem_union.mp hs with hb | hn
      · obtain ⟨hsD, h1, h2⟩ := (hmem_base s).mp hb
        have hreps : rep s = s := by simp [rep, h1, h2]
        exact ⟨s, hsD, by rw [hreps], by rw [hreps]⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hn
        rcases hn with rfl | rfl
        · have hrep1 : rep t₁ = t₁' := by simp [rep]
          exact ⟨t₁, ht₁, by rw [hrep1], by rw [hrep1]⟩
        · have hrep1 : rep t₁ = t₁' := by simp [rep]
          exact ⟨t₁, ht₁, by rw [hrep1]; exact Relation.ReflTransGen.single hadj_12'.2,
            by rw [hrep1]; exact Relation.ReflTransGen.single hadj_12'.1⟩
    obtain ⟨x₁, hx₁, h1f, _⟩ := hlift s₁ hs₁
    obtain ⟨x₂, hx₂, _, h2b⟩ := hlift s₂ hs₂
    exact (h1f.trans (hpath_rep x₁ hx₁ x₂ hx₂)).trans h2b
  · -- hull_bd
    rw [hhull_eq]; exact D.hull_bd
  · -- hull_out
    rw [hhull_eq]; exact D.hull_out
  · -- hull_in
    rw [hhull_eq]; exact D.hull_in
  · -- hull_bal
    rw [hhull_eq]; exact D.hull_bal

/-- Difference of lifted planes of two triangles sharing directed edge (a, c). -/
lemma planeVal_diff_shared {a b c d x : ℝ × ℝ} {za zb zc zd : ℝ}
    (habc : orient a b c ≠ 0) (hacd : orient a c d ≠ 0) :
    planeVal a c d za zc zd x - planeVal a b c za zb zc x =
      (orient a c x / orient a c d) * (zd - planeVal a b c za zb zc d) := by
  dsimp [planeVal]
  field_simp [habc, hacd]
  dsimp [orient]; ring

/-- Recover canonical triangle mkTri representation from a directed edge (u, v) ∈ triDirEdges t. -/
lemma tri_eq_mkTri_of_dirEdge {n : ℕ} {Q : Fin n → ℝ × ℝ} {D : ValidTri Q}
    {t : Fin n × Fin n × Fin n} (ht : t ∈ D.tris) {u v : Fin n} (huv : (u, v) ∈ triDirEdges t) :
    ∃ w : Fin n, t = mkTri u v w ∧ 0 < orient (Q u) (Q v) (Q w) := by
  have hcan := D.canon t ht
  dsimp [triDirEdges] at huv; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at huv
  have hmk_self : ∀ (x y z : Fin n), x < y → x < z → mkTri x y z = (x, y, z) := by
    intro x y z h1 h2; dsimp [mkTri]; simp [h1.le, h2.le]
  have hmk_cyc1 : ∀ (x y z : Fin n), x < y → x < z → mkTri y z x = (x, y, z) := by
    intro x y z h1 h2; dsimp [mkTri]
    have hnyx : ¬(y ≤ z ∧ y ≤ x) := fun h => (not_le_of_gt h1) h.2
    have hnzx : ¬z ≤ x := not_le_of_gt h2
    simp [hnyx, hnzx]
  have hmk_cyc2 : ∀ (x y z : Fin n), x < y → x < z → mkTri z x y = (x, y, z) := by
    intro x y z h1 h2; dsimp [mkTri]
    have hnzx : ¬(z ≤ x ∧ z ≤ y) := fun h => (not_le_of_gt h2) h.1
    simp [hnzx, h1.le]
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨t.2.2, (hmk_self t.1 t.2.1 t.2.2 hcan.1 hcan.2.1).symm, hcan.2.2⟩
  · exact ⟨t.1, (hmk_cyc1 t.1 t.2.1 t.2.2 hcan.1 hcan.2.1).symm, by rw [← orient_cyc]; exact hcan.2.2⟩
  · exact ⟨t.2.1, (hmk_cyc2 t.1 t.2.1 t.2.2 hcan.1 hcan.2.1).symm, by rw [orient_cyc]; exact hcan.2.2⟩

set_option maxHeartbeats 600000 in
/-- Local convexity across every interior edge implies global supporting plane for every triangle. -/
lemma local_to_global_convex {n : ℕ} {Q : Fin n → ℝ × ℝ} (hQ : Function.Injective Q)
    (D : ValidTri Q) (z : Fin n → ℝ)
    (hlocal : ∀ t₁ ∈ D.tris, ∀ t₂ ∈ D.tris, ∀ a b c d : Fin n,
      t₁ = mkTri a b c → t₂ = mkTri a c d →
      planeVal (Q a) (Q b) (Q c) (z a) (z b) (z c) (Q d) ≤ z d) :
    ∀ t₀ ∈ D.tris, ∀ m : Fin n,
      planeVal (Q t₀.1) (Q t₀.2.1) (Q t₀.2.2) (z t₀.1) (z t₀.2.1) (z t₀.2.2) (Q m) ≤ z m := by
  intro t₀ ht₀ m
  have hcan₀ := D.canon t₀ ht₀
  by_cases hm_vert : m = t₀.1 ∨ m = t₀.2.1 ∨ m = t₀.2.2
  · rcases hm_vert with rfl | rfl | rfl
    · rw [planeVal_a hcan₀.2.2.ne']
    · rw [planeVal_b hcan₀.2.2.ne']
    · rw [planeVal_c hcan₀.2.2.ne']
  push Not at hm_vert
  let P_t : Fin n × Fin n × Fin n → ℝ × ℝ → ℝ :=
    fun t x => planeVal (Q t.1) (Q t.2.1) (Q t.2.2) (z t.1) (z t.2.1) (z t.2.2) x
  -- Perturb barycenter X0 of t₀ so segment [X0', Q m) avoids all vertices Q v
  let X0 : ℝ × ℝ := (((Q t₀.1).1 + (Q t₀.2.1).1 + (Q t₀.2.2).1) / 3,
                      ((Q t₀.1).2 + (Q t₀.2.1).2 + (Q t₀.2.2).2) / 3)
  have hX0_open : X0 ∈ triOpen Q t₀ := by
    rw [triOpen_iff_edges]
    have e1 : orient (Q t₀.1) (Q t₀.2.1) X0 = orient (Q t₀.1) (Q t₀.2.1) (Q t₀.2.2) / 3 := by dsimp [orient, X0]; ring
    have e2 : orient (Q t₀.2.1) (Q t₀.2.2) X0 = orient (Q t₀.1) (Q t₀.2.1) (Q t₀.2.2) / 3 := by dsimp [orient, X0]; ring
    have e3 : orient (Q t₀.2.2) (Q t₀.1) X0 = orient (Q t₀.1) (Q t₀.2.1) (Q t₀.2.2) / 3 := by dsimp [orient, X0]; ring
    exact ⟨by linarith [hcan₀.2.2], by linarith [hcan₀.2.2], by linarith [hcan₀.2.2]⟩
  have hQm_not_t0 : Q m ∉ triClosed Q t₀ := fun h => by
    rcases D.no_interior_pt t₀ ht₀ m h with h1 | h1 | h1
    · exact hm_vert.1 h1
    · exact hm_vert.2.1 h1
    · exact hm_vert.2.2 h1
  have hX0_ne_Qm : X0 ≠ Q m := fun h => hQm_not_t0 (h ▸ triClosed_iff_edges.mpr (by
    have := triOpen_iff_edges.mp hX0_open; exact ⟨this.1.le, this.2.1.le, this.2.2.le⟩))
  let Q_other : Fin n → ℝ × ℝ := fun v => if v = m then X0 else Q v
  have hQ_other_ne : ∀ v : Fin n, Q_other v ≠ Q m := fun v => by
    dsimp [Q_other]; split_ifs with h
    · exact hX0_ne_Qm
    · exact fun heq => h (hQ heq)
  -- Wait: exists_avoiding_pt takes Q in triOpen Q t₀; apply it with Q' = Q on t₀? No, Q_other agrees with Q on t₀.1, t₀.2.1, t₀.2.2!
  have hQ_other_t0 : Q_other t₀.1 = Q t₀.1 ∧ Q_other t₀.2.1 = Q t₀.2.1 ∧ Q_other t₀.2.2 = Q t₀.2.2 := by
    refine ⟨?_, ?_, ?_⟩ <;> (dsimp [Q_other]; split_ifs with h <;> [exact (by tauto); rfl])
  have hX0_open' : X0 ∈ triOpen Q_other t₀ := by
    rw [triOpen_iff_edges, hQ_other_t0.1, hQ_other_t0.2.1, hQ_other_t0.2.2]
    exact triOpen_iff_edges.mp hX0_open
  obtain ⟨X0', hX0'_open', _, havoid'⟩ := exists_avoiding_pt hX0_open' hX0_ne_Qm hQ_other_ne
    (P := fun _ => True) ⟨1, one_pos, fun _ _ _ => trivial⟩
  have hX0'_open : X0' ∈ triOpen Q t₀ := by
    rw [triOpen_iff_edges] at hX0'_open' ⊢
    rw [hQ_other_t0.1, hQ_other_t0.2.1, hQ_other_t0.2.2] at hX0'_open'; exact hX0'_open'
  have hX0'_ne_Qm : X0' ≠ Q m := fun h => hQm_not_t0 (h ▸ triClosed_iff_edges.mpr (by
    have := triOpen_iff_edges.mp hX0'_open; exact ⟨this.1.le, this.2.1.le, this.2.2.le⟩))
  let seg : ℝ → ℝ × ℝ := fun s => (X0'.1 + s * ((Q m).1 - X0'.1), X0'.2 + s * ((Q m).2 - X0'.2))
  have havoid : ∀ v : Fin n, ∀ s : ℝ, 0 ≤ s → s < 1 → seg s ≠ Q v := by
    intro v s hs0 hs1 heq
    by_cases hvm : v = m
    · subst hvm
      have h1 : (1 - s) * ((Q v).1 - X0'.1) = 0 := by have := congrArg Prod.fst heq; dsimp [seg] at this; linarith
      have h2 : (1 - s) * ((Q v).2 - X0'.2) = 0 := by have := congrArg Prod.snd heq; dsimp [seg] at this; linarith
      have h1s : 1 - s ≠ 0 := by linarith
      exact hX0'_ne_Qm (Prod.ext (by linarith [(mul_eq_zero.mp h1).resolve_left h1s])
                                 (by linarith [(mul_eq_zero.mp h2).resolve_left h1s]))
    · have hQo : Q_other v = Q v := by dsimp [Q_other]; simp [hvm]
      exact havoid' v s hs0 hs1.le (hQo.symm ▸ heq)
  let sl : Fin n × Fin n × Fin n → ℝ := fun t => P_t t (Q m) - P_t t X0'
  have hP_aff : ∀ t (s : ℝ), P_t t (seg s) = P_t t X0' + s * sl t := by
    intro t s
    have hseg : seg s = ((1 - s) * X0'.1 + s * (Q m).1, (1 - s) * X0'.2 + s * (Q m).2) :=
      Prod.ext (by dsimp [seg]; ring) (by dsimp [seg]; ring)
    dsimp [P_t, sl]; rw [hseg, planeVal_convex]; ring
  have hcont_or : ∀ a b : ℝ × ℝ, Continuous (fun s => orient a b (seg s)) := fun a b => by
    dsimp [orient, seg]; fun_prop
  have hclosed_tri : ∀ t : Fin n × Fin n × Fin n, IsClosed {s : ℝ | seg s ∈ triClosed Q t} := fun t => by
    have heq : {s : ℝ | seg s ∈ triClosed Q t} =
        {s : ℝ | 0 ≤ orient (Q t.1) (Q t.2.1) (seg s)} ∩
        ({s : ℝ | 0 ≤ orient (Q t.2.1) (Q t.2.2) (seg s)} ∩
         {s : ℝ | 0 ≤ orient (Q t.2.2) (Q t.1) (seg s)}) := by ext s; exact triClosed_iff_edges
    rw [heq]
    exact (isClosed_le continuous_const (hcont_or _ _)).inter
      ((isClosed_le continuous_const (hcont_or _ _)).inter (isClosed_le continuous_const (hcont_or _ _)))
  let B : Set ℝ := Set.Icc (0 : ℝ) 1 ∩
    ⋃ t ∈ D.tris.filter (fun t => sl t₀ ≤ sl t),
      ({s : ℝ | seg s ∈ triClosed Q t} ∩ {s : ℝ | P_t t₀ (seg s) ≤ P_t t (seg s)})
  have hB_closed : IsClosed B := by
    refine isClosed_Icc.inter ((D.tris.filter _).finite_toSet.isClosed_biUnion fun t _ => ?_)
    refine (hclosed_tri t).inter ?_
    have hc1 : Continuous (fun s => P_t t₀ (seg s)) := by simp_rw [hP_aff]; fun_prop
    have hc2 : Continuous (fun s => P_t t (seg s)) := by simp_rw [hP_aff]; fun_prop
    exact isClosed_le hc1 hc2
  have hB_ne : B.Nonempty := by
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, Set.mem_biUnion (Finset.mem_filter.mpr ⟨ht₀, le_rfl⟩) ⟨?_, show P_t t₀ (seg 0) ≤ P_t t₀ (seg 0) from le_rfl⟩⟩
    show seg 0 ∈ triClosed Q t₀
    have h0 : seg 0 = X0' := Prod.ext (by simp [seg]) (by simp [seg])
    rw [h0, triClosed_iff_edges]; have := triOpen_iff_edges.mp hX0'_open
    exact ⟨this.1.le, this.2.1.le, this.2.2.le⟩
  have hB_bdd : BddAbove B := ⟨1, fun _ hs => hs.1.2⟩
  let sstar := sSup B
  have hsstar_mem : sstar ∈ B := hB_closed.csSup_mem hB_ne hB_bdd
  have hs0 : 0 ≤ sstar := hsstar_mem.1.1
  have hs1_le : sstar ≤ 1 := hsstar_mem.1.2
  obtain ⟨t, htF, ht_cl, ht_ge⟩ := Set.mem_iUnion₂.mp hsstar_mem.2
  change seg sstar ∈ triClosed Q t at ht_cl
  change P_t t₀ (seg sstar) ≤ P_t t (seg sstar) at ht_ge
  obtain ⟨htD, hsl_ge⟩ := Finset.mem_filter.mp htF
  have hsstar_eq1 : sstar = 1 := by
    by_contra hne1
    have hs1 : sstar < 1 := hs1_le.lt_of_ne hne1
    have hnot_gt : ∀ s : ℝ, sstar < s → s ≤ 1 → s ∉ B := fun s hgt _ hmem =>
      not_lt_of_ge (le_csSup hB_bdd hmem) hgt
    have hcan := D.canon t htD
    have hstep_tri : ∀ t' ∈ D.tris, sl t₀ ≤ sl t' → P_t t₀ (seg sstar) ≤ P_t t' (seg sstar) →
        ∀ ε : ℝ, 0 < ε → sstar + ε ≤ 1 → seg (sstar + ε) ∈ triClosed Q t' → False := by
      intro t' ht' hsl' hge' ε hε hle1 hcl'
      have hge_eps : P_t t₀ (seg (sstar + ε)) ≤ P_t t' (seg (sstar + ε)) := by
        rw [hP_aff t₀ (sstar + ε), hP_aff t' (sstar + ε)]
        rw [hP_aff t₀ sstar, hP_aff t' sstar] at hge'
        nlinarith only [hge', hsl', hε]
      exact hnot_gt (sstar + ε) (by linarith) hle1
        ⟨⟨by linarith, hle1⟩, Set.mem_biUnion (Finset.mem_filter.mpr ⟨ht', hsl'⟩) ⟨hcl', hge_eps⟩⟩
    -- seg sstar cannot be in triOpen Q t
    have hnot_open : seg sstar ∉ triOpen Q t := by
      intro hopen
      rw [triOpen_iff_edges] at hopen
      have hev := ((hcont_or (Q t.1) (Q t.2.1)).continuousAt.eventually (lt_mem_nhds hopen.1)).and
        (((hcont_or (Q t.2.1) (Q t.2.2)).continuousAt.eventually (lt_mem_nhds hopen.2.1)).and
         ((hcont_or (Q t.2.2) (Q t.1)).continuousAt.eventually (lt_mem_nhds hopen.2.2)))
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨r, hr, hball⟩ := hev
      let ε := min ((1 - sstar) / 2) (r / 2)
      have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
      have hdist : dist (sstar + ε) sstar < r := by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε0]
        exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
      obtain ⟨o1, o2, o3⟩ := hball hdist
      exact hstep_tri t htD hsl_ge ht_ge ε hε0 (by linarith [min_le_left ((1 - sstar) / 2) (r / 2)])
        (triClosed_iff_edges.mpr ⟨o1.le, o2.le, o3.le⟩)
    -- Analyze the boundary edge (c, a) ∈ triDirEdges t containing seg sstar
    have h_edge : ∀ (c a b : Fin n), (c, a) ∈ triDirEdges t →
        t = mkTri a b c → 0 < orient (Q a) (Q b) (Q c) →
        orient (Q c) (Q a) (seg sstar) = 0 →
        0 ≤ orient (Q a) (Q b) (seg sstar) → 0 ≤ orient (Q b) (Q c) (seg sstar) →
        (∀ x, x ∈ triClosed Q t ↔ 0 ≤ orient (Q c) (Q a) x ∧ 0 ≤ orient (Q a) (Q b) x ∧ 0 ≤ orient (Q b) (Q c) x) →
        False := by
      intro c a b hca ht_mk habc h0 hab hbc htri_iff
      have hsum : orient (Q a) (Q b) (seg sstar) + orient (Q b) (Q c) (seg sstar) +
          orient (Q c) (Q a) (seg sstar) = orient (Q a) (Q b) (Q c) := by dsimp [orient]; ring
      have hcram : orient (Q a) (Q b) (Q c) * (seg sstar).1 =
            orient (Q b) (Q c) (seg sstar) * (Q a).1 + orient (Q c) (Q a) (seg sstar) * (Q b).1 +
            orient (Q a) (Q b) (seg sstar) * (Q c).1 ∧
          orient (Q a) (Q b) (Q c) * (seg sstar).2 =
            orient (Q b) (Q c) (seg sstar) * (Q a).2 + orient (Q c) (Q a) (seg sstar) * (Q b).2 +
            orient (Q a) (Q b) (seg sstar) * (Q c).2 := by dsimp [orient]; constructor <;> ring
      have hab_pos : 0 < orient (Q a) (Q b) (seg sstar) := by
        apply hab.lt_of_ne; intro hab0
        have hbc_eq : orient (Q b) (Q c) (seg sstar) = orient (Q a) (Q b) (Q c) := by linarith
        have h1 : (seg sstar).1 = (Q a).1 := by
          have := hcram.1; rw [h0, ← hab0, hbc_eq] at this; nlinarith only [this, habc]
        have h2 : (seg sstar).2 = (Q a).2 := by
          have := hcram.2; rw [h0, ← hab0, hbc_eq] at this; nlinarith only [this, habc]
        exact havoid a sstar hs0 hs1 (Prod.ext h1 h2)
      have hbc_pos : 0 < orient (Q b) (Q c) (seg sstar) := by
        apply hbc.lt_of_ne; intro hbc0
        have hab_eq : orient (Q a) (Q b) (seg sstar) = orient (Q a) (Q b) (Q c) := by linarith
        have h1 : (seg sstar).1 = (Q c).1 := by
          have := hcram.1; rw [h0, ← hbc0, hab_eq] at this; nlinarith only [this, habc]
        have h2 : (seg sstar).2 = (Q c).2 := by
          have := hcram.2; rw [h0, ← hbc0, hab_eq] at this; nlinarith only [this, habc]
        exact havoid c sstar hs0 hs1 (Prod.ext h1 h2)
      -- Must have orient (Q c) (Q a) (Q m) < 0 (else seg (sstar + ε) stays in triClosed Q t!)
      have hca_m_neg : orient (Q c) (Q a) (Q m) < 0 := by
        by_contra hge; push Not at hge
        have hev := ((hcont_or (Q a) (Q b)).continuousAt.eventually (lt_mem_nhds hab_pos)).and
          ((hcont_or (Q b) (Q c)).continuousAt.eventually (lt_mem_nhds hbc_pos))
        rw [Metric.eventually_nhds_iff] at hev
        obtain ⟨r, hr, hball⟩ := hev
        let ε := min ((1 - sstar) / 2) (r / 2)
        have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
        have hdist : dist (sstar + ε) sstar < r := by
          rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε0]
          exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
        obtain ⟨oab, obc⟩ := hball hdist
        have haff : (1 - sstar) * orient (Q c) (Q a) (seg (sstar + ε)) = ε * orient (Q c) (Q a) (Q m) := by
          have h1 : orient (Q c) (Q a) (seg (sstar + ε)) =
              (1 - (sstar + ε)) * orient (Q c) (Q a) X0' + (sstar + ε) * orient (Q c) (Q a) (Q m) := by
            dsimp [orient, seg]; ring
          have h2 : orient (Q c) (Q a) (seg sstar) =
              (1 - sstar) * orient (Q c) (Q a) X0' + sstar * orient (Q c) (Q a) (Q m) := by
            dsimp [orient, seg]; ring
          rw [h0] at h2; linear_combination (1 - sstar) * h1 - (1 - sstar - ε) * h2
        have hca_ge : 0 ≤ orient (Q c) (Q a) (seg (sstar + ε)) := by
          have h1s : 0 < 1 - sstar := by linarith
          nlinarith only [haff, h1s, hε0, hge]
        exact hstep_tri t htD hsl_ge ht_ge ε hε0 (by linarith [min_le_left ((1 - sstar) / 2) (r / 2)])
          ((htri_iff _).mpr ⟨hca_ge, oab.le, obc.le⟩)
      -- So (c, a) cannot be a hull edge (by D.hull_bd), hence (a, c) ∈ dirEdgesOf D.tris!
      have hac_mem : (a, c) ∈ dirEdgesOf D.tris := by
        by_contra hnot
        have hhull : (c, a) ∈ hullDirEdges D.tris :=
          Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨t, htD, hca⟩, hnot⟩
        linarith [D.hull_bd (c, a) hhull m]
      obtain ⟨t₂, ht₂D, hac_t₂⟩ := Finset.mem_biUnion.mp hac_mem
      obtain ⟨d, ht₂_mk, hacd⟩ := tri_eq_mkTri_of_dirEdge ht₂D hac_t₂
      have hloc := hlocal t htD t₂ ht₂D a b c d ht_mk ht₂_mk
      -- Show P_t t₂ (seg sstar) = P_t t (seg sstar) and sl t ≤ sl t₂
      have hPt_eq : ∀ x, P_t t x = planeVal (Q a) (Q b) (Q c) (z a) (z b) (z c) x := fun x => by
        dsimp [P_t]; rw [ht_mk, planeVal_mkTri]
      have hPt2_eq : ∀ x, P_t t₂ x = planeVal (Q a) (Q c) (Q d) (z a) (z c) (z d) x := fun x => by
        dsimp [P_t]; rw [ht₂_mk, planeVal_mkTri]
      have hdiff : ∀ x, P_t t₂ x - P_t t x =
          (orient (Q a) (Q c) x / orient (Q a) (Q c) (Q d)) *
          (z d - planeVal (Q a) (Q b) (Q c) (z a) (z b) (z c) (Q d)) := fun x => by
        rw [hPt_eq, hPt2_eq]; exact planeVal_diff_shared habc.ne' hacd.ne'
      have hac_sstar : orient (Q a) (Q c) (seg sstar) = 0 := by
        have : orient (Q a) (Q c) (seg sstar) = -orient (Q c) (Q a) (seg sstar) := by dsimp [orient]; ring
        linarith
      have ht2_ge : P_t t₀ (seg sstar) ≤ P_t t₂ (seg sstar) := by
        have := hdiff (seg sstar); rw [hac_sstar, zero_div, zero_mul] at this; linarith
      have hsl2_ge : sl t₀ ≤ sl t₂ := by
        have hdm := hdiff (Q m); have hdx := hdiff X0'
        have hac_m : 0 < orient (Q a) (Q c) (Q m) := by
          have : orient (Q a) (Q c) (Q m) = -orient (Q c) (Q a) (Q m) := by dsimp [orient]; ring
          linarith
        have haff_x : (1 - sstar) * (orient (Q a) (Q c) (Q m) - orient (Q a) (Q c) X0') =
            orient (Q a) (Q c) (Q m) := by
          have h2 : orient (Q a) (Q c) (seg sstar) =
              (1 - sstar) * orient (Q a) (Q c) X0' + sstar * orient (Q a) (Q c) (Q m) := by
            dsimp [orient, seg]; ring
          linarith [hac_sstar, h2]
        have h1s : 0 < 1 - sstar := by linarith
        have hdx_pos : 0 < orient (Q a) (Q c) (Q m) - orient (Q a) (Q c) X0' := by
          nlinarith only [haff_x, h1s, hac_m]
        have hdiff_sl : sl t₂ - sl t =
            ((orient (Q a) (Q c) (Q m) - orient (Q a) (Q c) X0') / orient (Q a) (Q c) (Q d)) *
            (z d - planeVal (Q a) (Q b) (Q c) (z a) (z b) (z c) (Q d)) := by
          dsimp [sl]; linear_combination hdm - hdx
        have hnonneg : 0 ≤ sl t₂ - sl t := by
          rw [hdiff_sl]; exact mul_nonneg (div_nonneg hdx_pos.le hacd.le) (by linarith)
        linarith
      -- Now seg (sstar + ε) ∈ triClosed Q t₂ for small ε > 0!
      let lam : ℝ := orient (Q a) (Q b) (seg sstar) / orient (Q a) (Q b) (Q c)
      have hlam0 : 0 < lam := div_pos hab_pos habc
      have hlam1 : lam < 1 := by dsimp [lam]; rw [div_lt_one habc]; linarith
      have h1sub : 1 - lam = orient (Q b) (Q c) (seg sstar) / orient (Q a) (Q b) (Q c) := by
        dsimp [lam]; rw [one_sub_div habc.ne']; congr 1; linarith
      have hseg_eq : seg sstar = ((1 - lam) * (Q a).1 + lam * (Q c).1, (1 - lam) * (Q a).2 + lam * (Q c).2) := by
        have hc1 := hcram.1; have hc2 := hcram.2; rw [h0, zero_mul, add_zero] at hc1 hc2
        rw [h1sub]; dsimp [lam]; apply Prod.ext
        · dsimp; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff habc.ne']; linarith
        · dsimp; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff habc.ne']; linarith
      have ho_cd : 0 < orient (Q c) (Q d) (seg sstar) := by
        rw [hseg_eq]
        have : orient (Q c) (Q d) ((1 - lam) * (Q a).1 + lam * (Q c).1, (1 - lam) * (Q a).2 + lam * (Q c).2) =
            (1 - lam) * orient (Q a) (Q c) (Q d) := by dsimp [orient]; ring
        rw [this]; exact mul_pos (by linarith) hacd
      have ho_da : 0 < orient (Q d) (Q a) (seg sstar) := by
        rw [hseg_eq]
        have : orient (Q d) (Q a) ((1 - lam) * (Q a).1 + lam * (Q c).1, (1 - lam) * (Q a).2 + lam * (Q c).2) =
            lam * orient (Q a) (Q c) (Q d) := by dsimp [orient]; ring
        rw [this]; exact mul_pos hlam0 hacd
      have hev := ((hcont_or (Q c) (Q d)).continuousAt.eventually (lt_mem_nhds ho_cd)).and
        ((hcont_or (Q d) (Q a)).continuousAt.eventually (lt_mem_nhds ho_da))
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨r, hr, hball⟩ := hev
      let ε := min ((1 - sstar) / 2) (r / 2)
      have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
      have hdist : dist (sstar + ε) sstar < r := by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε0]
        exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
      obtain ⟨ocd, oda⟩ := hball hdist
      have hac_eps : 0 ≤ orient (Q a) (Q c) (seg (sstar + ε)) := by
        have haff : (1 - sstar) * orient (Q a) (Q c) (seg (sstar + ε)) = ε * orient (Q a) (Q c) (Q m) := by
          have h1 : orient (Q a) (Q c) (seg (sstar + ε)) =
              (1 - (sstar + ε)) * orient (Q a) (Q c) X0' + (sstar + ε) * orient (Q a) (Q c) (Q m) := by
            dsimp [orient, seg]; ring
          have h2 : orient (Q a) (Q c) (seg sstar) =
              (1 - sstar) * orient (Q a) (Q c) X0' + sstar * orient (Q a) (Q c) (Q m) := by
            dsimp [orient, seg]; ring
          rw [hac_sstar] at h2; linear_combination (1 - sstar) * h1 - (1 - sstar - ε) * h2
        have h1s : 0 < 1 - sstar := by linarith
        have hac_m : 0 < orient (Q a) (Q c) (Q m) := by
          have : orient (Q a) (Q c) (Q m) = -orient (Q c) (Q a) (Q m) := by dsimp [orient]; ring
          linarith
        nlinarith only [haff, h1s, hε0, hac_m]
      have hcl2 : seg (sstar + ε) ∈ triClosed Q t₂ := by
        rw [ht₂_mk, triClosed_mkTri]
        refine ⟨by rw [orient_cyc]; exact ocd.le,
                by have : orient (Q a) (seg (sstar + ε)) (Q d) = orient (Q d) (Q a) (seg (sstar + ε)) := by dsimp [orient]; ring
                   linarith [oda], hac_eps⟩
      exact hstep_tri t₂ ht₂D hsl2_ge ht2_ge ε hε0 (by linarith [min_le_left ((1 - sstar) / 2) (r / 2)]) hcl2
    have hte := triClosed_iff_edges.mp ht_cl
    have hmk_self : t = mkTri t.1 t.2.1 t.2.2 := by
      dsimp [mkTri]; simp [hcan.1.le, hcan.2.1.le]
    by_cases h1 : orient (Q t.2.2) (Q t.1) (seg sstar) = 0
    · exact h_edge t.2.2 t.1 t.2.1 (by dsimp [triDirEdges]; simp) hmk_self hcan.2.2 h1 hte.1 hte.2.1
        (fun x => by rw [triClosed_iff_edges]; tauto)
    · by_cases h2 : orient (Q t.1) (Q t.2.1) (seg sstar) = 0
      · have hmk2 : t = mkTri t.2.1 t.2.2 t.1 := by
          dsimp [mkTri]
          have h1' : ¬(t.2.1 ≤ t.2.2 ∧ t.2.1 ≤ t.1) := fun h => (not_le_of_gt hcan.1) h.2
          have h2' : ¬t.2.2 ≤ t.1 := not_le_of_gt hcan.2.1
          simp [h1', h2']
        exact h_edge t.1 t.2.1 t.2.2 (by dsimp [triDirEdges]; simp) hmk2
          (by rw [← orient_cyc]; exact hcan.2.2) h2 hte.2.1 hte.2.2
          (fun _ => triClosed_iff_edges)
      · have h3 : orient (Q t.2.1) (Q t.2.2) (seg sstar) = 0 := by
          by_contra h3; exact hnot_open (triOpen_iff_edges.mpr
            ⟨hte.1.lt_of_ne' h2, hte.2.1.lt_of_ne' h3, hte.2.2.lt_of_ne' h1⟩)
        have hmk3 : t = mkTri t.2.2 t.1 t.2.1 := by
          dsimp [mkTri]
          have h1' : ¬(t.2.2 ≤ t.1 ∧ t.2.2 ≤ t.2.1) := fun h => (not_le_of_gt hcan.2.1) h.1
          simp [h1', hcan.1.le]
        exact h_edge t.2.1 t.2.2 t.1 (by dsimp [triDirEdges]; simp) hmk3
          (by rw [orient_cyc]; exact hcan.2.2) h3 hte.2.2 hte.1
          (fun x => by rw [triClosed_iff_edges]; tauto)
  -- At sstar = 1, seg 1 = Q m ∈ triClosed Q t, so m is a vertex of t, hence P_t t (Q m) = z m!
  have hseg1 : seg sstar = Q m := Prod.ext (by dsimp [seg]; rw [hsstar_eq1]; ring) (by dsimp [seg]; rw [hsstar_eq1]; ring)
  rw [hseg1] at ht_cl ht_ge
  have hcan := D.canon t htD
  have hval_t : P_t t (Q m) = z m := by
    dsimp [P_t]
    rcases D.no_interior_pt t htD m ht_cl with rfl | rfl | rfl
    · exact planeVal_a hcan.2.2.ne'
    · exact planeVal_b hcan.2.2.ne'
    · exact planeVal_c hcan.2.2.ne'
  rw [hval_t] at ht_ge
  exact ht_ge

lemma klein_injective {n : ℕ} {p : Fin n → Vec3} (hp : ∀ i, isHPoint (p i))
    (hp_inj : Function.Injective p) : Function.Injective (fun i => klein (p i)) := by
  intro i j hij
  have hi := hp i; have hj := hp j
  have hti : 0 < (p i).t := by linarith [hi.1]
  have htj : 0 < (p j).t := by linarith [hj.1]
  have hx : (p i).x / (p i).t = (p j).x / (p j).t := congrArg Prod.fst hij
  have hy : (p i).y / (p i).t = (p j).y / (p j).t := congrArg Prod.snd hij
  have hxi : (p i).x * (p j).t = (p j).x * (p i).t := (div_eq_div_iff hti.ne' htj.ne').mp hx
  have hyi : (p i).y * (p j).t = (p j).y * (p i).t := (div_eq_div_iff hti.ne' htj.ne').mp hy
  have ht_sq : (p i).t ^ 2 = (p j).t ^ 2 := by
    have ei : (p i).t ^ 2 - (p i).x ^ 2 - (p i).y ^ 2 = 1 := hi.2
    have ej : (p j).t ^ 2 - (p j).x ^ 2 - (p j).y ^ 2 = 1 := hj.2
    have h1 : (p j).t ^ 2 * ((p i).t ^ 2 - (p i).x ^ 2 - (p i).y ^ 2) =
        (p i).t ^ 2 * ((p j).t ^ 2 - (p j).x ^ 2 - (p j).y ^ 2) := by
      linear_combination -((p i).x * (p j).t + (p j).x * (p i).t) * hxi -
        ((p i).y * (p j).t + (p j).y * (p i).t) * hyi
    rw [ei, ej, mul_one, mul_one] at h1; exact h1.symm
  have ht_eq : (p i).t = (p j).t := by nlinarith only [ht_sq, hti, htj]
  have hx_eq : (p i).x = (p j).x := by rw [ht_eq] at hxi; exact mul_right_cancel₀ htj.ne' hxi
  have hy_eq : (p i).y = (p j).y := by rw [ht_eq] at hyi; exact mul_right_cancel₀ htj.ne' hyi
  exact hp_inj (by cases pi : p i; cases pj : p j; simp only [pi, pj] at hx_eq hy_eq ht_eq; subst hx_eq; subst hy_eq; subst ht_eq; rfl)

/-- Existence of a hyperbolic Delaunay triangulation (every lifted triangle plane supports all vertices). -/
lemma exists_delaunay_tri {n : ℕ} (hn : 3 ≤ n) (p : Fin n → Vec3)
    (hp : ∀ i, isHPoint (p i)) (hp_inj : Function.Injective p)
    (hnoncol : ∃ i j k : Fin n, det3 (p i) (p j) (p k) ≠ 0) :
    ∃ D : ValidTri (fun i => klein (p i)),
      ∀ t ∈ D.tris, ∀ m : Fin n,
        planeVal (klein (p t.1)) (klein (p t.2.1)) (klein (p t.2.2))
          (liftZ (p t.1)) (liftZ (p t.2.1)) (liftZ (p t.2.2)) (klein (p m)) ≤ liftZ (p m) := by
  let Q : Fin n → ℝ × ℝ := fun i => klein (p i)
  let z : Fin n → ℝ := fun i => liftZ (p i)
  have hQ_inj : Function.Injective Q := klein_injective hp hp_inj
  have hnoncol_Q : ∃ i j k : Fin n, orient (Q i) (Q j) (Q k) ≠ 0 := by
    obtain ⟨i, j, k, hne⟩ := hnoncol
    refine ⟨i, j, k, ?_⟩
    dsimp [Q]; rw [orient_klein (hp i) (hp j) (hp k)]
    have h1 : 0 < (p i).t := by linarith [(hp i).1]
    have h2 : 0 < (p j).t := by linarith [(hp j).1]
    have h3 : 0 < (p k).t := by linarith [(hp k).1]
    exact div_ne_zero hne (mul_ne_zero (mul_ne_zero h1.ne' h2.ne') h3.ne')
  obtain ⟨D0⟩ := exists_validTri hn Q hQ_inj hnoncol_Q
  classical
  let allValid : Finset (Finset (Fin n × Fin n × Fin n)) :=
    Finset.univ.filter (fun T => ∃ D : ValidTri Q, D.tris = T)
  have hall_ne : allValid.Nonempty := ⟨D0.tris, Finset.mem_filter.mpr ⟨Finset.mem_univ _, D0, rfl⟩⟩
  obtain ⟨Tstar, hTstar_mem, hTstar_min⟩ := Finset.exists_min_image allValid (totalWeight Q z) hall_ne
  obtain ⟨Dstar, hDstar_eq⟩ := (Finset.mem_filter.mp hTstar_mem).2
  refine ⟨Dstar, local_to_global_convex hQ_inj Dstar z ?_⟩
  intro t₁ ht₁ t₂ ht₂ a b c d heq₁ heq₂
  by_contra hlt; push Not at hlt
  have habc : 0 < orient (Q a) (Q b) (Q c) := by
    have hcan := (Dstar.canon t₁ ht₁).2.2
    rw [heq₁] at hcan; dsimp [mkTri] at hcan
    split_ifs at hcan <;> [exact hcan; (rw [← orient_cyc] at hcan; exact hcan); (rw [orient_cyc] at hcan; exact hcan)]
  have hacd : 0 < orient (Q a) (Q c) (Q d) := by
    have hcan := (Dstar.canon t₂ ht₂).2.2
    rw [heq₂] at hcan; dsimp [mkTri] at hcan
    split_ifs at hcan <;> [exact hcan; (rw [← orient_cyc] at hcan; exact hcan); (rw [orient_cyc] at hcan; exact hcan)]
  obtain ⟨habd, hbcd⟩ := strict_convex_of_below_plane hp hp_inj habc hacd hlt
  obtain ⟨D', hD'_eq, ht12_ne, ht1'_not, ht2'_not, ht12'_ne⟩ :=
    flipTri Dstar ht₁ ht₂ heq₁ heq₂ habd hbcd
  have hD'_mem : D'.tris ∈ allValid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, D', rfl⟩
  have hmin := hTstar_min D'.tris hD'_mem
  rw [← hDstar_eq] at hmin
  -- Compute totalWeight Q z D'.tris - totalWeight Q z Dstar.tris < 0
  have hsum_old : totalWeight Q z Dstar.tris =
      totalWeight Q z ((Dstar.tris.erase t₁).erase t₂) + triWeight Q z t₁ + triWeight Q z t₂ := by
    dsimp [totalWeight]
    have hm2 : t₂ ∈ Dstar.tris.erase t₁ := Finset.mem_erase.mpr ⟨ht12_ne.symm, ht₂⟩
    rw [← Finset.add_sum_erase _ _ ht₁, ← Finset.add_sum_erase _ _ hm2]; ring
  have hsum_new : totalWeight Q z D'.tris =
      totalWeight Q z ((Dstar.tris.erase t₁).erase t₂) +
      triWeight Q z (mkTri a b d) + triWeight Q z (mkTri b c d) := by
    dsimp [totalWeight]; rw [hD'_eq]
    have hdisj : Disjoint ((Dstar.tris.erase t₁).erase t₂) {mkTri a b d, mkTri b c d} := by
      rw [Finset.disjoint_right]; intro t ht hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact ht1'_not (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
      · exact ht2'_not (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
    rw [Finset.sum_union hdisj, Finset.sum_pair ht12'_ne]; ring
  have hdiff : totalWeight Q z D'.tris - totalWeight Q z Dstar.tris =
      orient (Q a) (Q b) (Q c) * (z d - planeVal (Q a) (Q b) (Q c) (z a) (z b) (z c) (Q d)) := by
    rw [hsum_new, hsum_old, heq₁, heq₂, triWeight_mkTri, triWeight_mkTri, triWeight_mkTri, triWeight_mkTri]
    have := flip_weight_diff (a := Q a) (b := Q b) (c := Q c) (d := Q d)
      (za := z a) (zb := z b) (zc := z c) (zd := z d) habc.ne'
    linarith
  have hneg : totalWeight Q z D'.tris - totalWeight Q z Dstar.tris < 0 := by
    rw [hdiff]; exact mul_neg_of_pos_of_neg habc (by linarith)
  linarith

/-- Every contact edge (mink = cosh d) of a d-separated configuration is an edge of any Delaunay triangulation. -/
lemma contact_edge_mem_delaunay {n : ℕ} {d : ℝ} (hd : 0 < d) {p : Fin n → Vec3}
    (hp : ∀ i, isHPoint (p i)) (hsep : ∀ i j : Fin n, i ≠ j → cosh d ≤ mink (p i) (p j))
    (D : ValidTri (fun i => klein (p i)))
    (hdel : ∀ t ∈ D.tris, ∀ m : Fin n,
      planeVal (klein (p t.1)) (klein (p t.2.1)) (klein (p t.2.2))
        (liftZ (p t.1)) (liftZ (p t.2.1)) (liftZ (p t.2.2)) (klein (p m)) ≤ liftZ (p m))
    {i j : Fin n} (_hij : i ≠ j) (hcontact : mink (p i) (p j) = cosh d) :
    mkEdge i j ∈ edgesOf D.tris := by
  let Q : Fin n → ℝ × ℝ := fun k => klein (p k)
  let z : Fin n → ℝ := fun k => liftZ (p k)
  have hti : 0 < (p i).t := by linarith [(hp i).1]
  have htj : 0 < (p j).t := by linarith [(hp j).1]
  have hc_pos : 0 < cosh (d / 2) := cosh_pos _
  -- Hyperbolic midpoint M = (p i + p j) / (2 * cosh (d/2))
  let M : Vec3 := ⟨((p i).x + (p j).x) / (2 * cosh (d / 2)),
                   ((p i).y + (p j).y) / (2 * cosh (d / 2)),
                   ((p i).t + (p j).t) / (2 * cosh (d / 2))⟩
  have hmink_M : ∀ k : Fin n, mink (p k) M = (mink (p k) (p i) + mink (p k) (p j)) / (2 * cosh (d / 2)) := by
    intro k; dsimp [mink, M]; ring
  have hcosh_d : cosh d = 2 * cosh (d / 2) ^ 2 - 1 := by
    have : cosh d = cosh (2 * (d / 2)) := by congr 1; ring
    rw [this, cosh_two_mul]; linarith [cosh_sq_sub_sinh_sq (d / 2)]
  have hmii : mink (p i) (p i) = 1 := by dsimp [mink]; linear_combination (hp i).2
  have hmjj : mink (p j) (p j) = 1 := by dsimp [mink]; linear_combination (hp j).2
  have hMi : mink (p i) M = cosh (d / 2) := by
    rw [hmink_M, hmii, hcontact, hcosh_d]; field_simp [hc_pos.ne']; ring
  have hMj : mink (p j) M = cosh (d / 2) := by
    have hsym : mink (p j) (p i) = cosh d := by rw [← hcontact]; dsimp [mink]; ring
    rw [hmink_M, hsym, hmjj, hcosh_d]; field_simp [hc_pos.ne']; ring
  have hMk_gt : ∀ k : Fin n, k ≠ i → k ≠ j → cosh (d / 2) < mink (p k) M := by
    intro k hki hkj
    rw [hmink_M, lt_div_iff₀ (by positivity : 0 < 2 * cosh (d / 2))]
    have h1 := hsep k i hki
    have h2 := hsep k j hkj
    have hc_gt1 : 1 < cosh (d / 2) := one_lt_cosh.mpr (by linarith)
    nlinarith only [h1, h2, hcosh_d, hc_gt1]
  -- Affine functional L(x) = (M.x * x.1 + M.y * x.2 - M.t) / cosh (d/2)
  let L : ℝ × ℝ → ℝ := fun x => (M.x * x.1 + M.y * x.2 - M.t) / cosh (d / 2)
  have hL_diff : ∀ k : Fin n, L (Q k) - z k = (1 - mink (p k) M / cosh (d / 2)) / (p k).t := by
    intro k; have htk : 0 < (p k).t := by linarith [(hp k).1]
    dsimp [L, Q, klein, z, liftZ, mink]; field_simp [hc_pos.ne', htk.ne']; ring
  have hLi : L (Q i) = z i := by have := hL_diff i; rw [hMi, div_self hc_pos.ne', sub_self, zero_div] at this; linarith
  have hLj : L (Q j) = z j := by have := hL_diff j; rw [hMj, div_self hc_pos.ne', sub_self, zero_div] at this; linarith
  have hLk_lt : ∀ k : Fin n, k ≠ i → k ≠ j → L (Q k) < z k := by
    intro k hki hkj
    have htk : 0 < (p k).t := by linarith [(hp k).1]
    have hgt := hMk_gt k hki hkj
    have hrat : 1 < mink (p k) M / cosh (d / 2) := (one_lt_div hc_pos).mpr hgt
    have := hL_diff k
    have hneg : (1 - mink (p k) M / cosh (d / 2)) / (p k).t < 0 :=
      div_neg_of_neg_of_pos (by linarith) htk
    linarith
  have hLk_le : ∀ k : Fin n, L (Q k) ≤ z k := fun k => by
    by_cases h1 : k = i
    · rw [h1, hLi]
    · by_cases h2 : k = j
      · rw [h2, hLj]
      · exact (hLk_lt k h1 h2).le
  -- Klein midpoint MK = (1 - lam) * Q i + lam * Q j with lam = t_j / (t_i + t_j) ∈ (0, 1)
  let lam := (p j).t / ((p i).t + (p j).t)
  have hlam0 : 0 < lam := div_pos htj (by linarith)
  have hlam1 : lam < 1 := by dsimp [lam]; rw [div_lt_one (by linarith)]; linarith
  let MK : ℝ × ℝ := ((1 - lam) * (Q i).1 + lam * (Q j).1, (1 - lam) * (Q i).2 + lam * (Q j).2)
  have hMK_conv : inConv Q MK := inConv_convex (mem_inConv_pt Q i) (mem_inConv_pt Q j) hlam0.le hlam1.le
  obtain ⟨t, htD, hMK_in⟩ := D.cover MK hMK_conv
  have hcan := D.canon t htD
  have hpos_t : 0 < orient (Q t.1) (Q t.2.1) (Q t.2.2) := hcan.2.2
  -- Barycentric coordinates of MK in t
  let μ1 := orient MK (Q t.2.1) (Q t.2.2) / orient (Q t.1) (Q t.2.1) (Q t.2.2)
  let μ2 := orient (Q t.1) MK (Q t.2.2) / orient (Q t.1) (Q t.2.1) (Q t.2.2)
  let μ3 := orient (Q t.1) (Q t.2.1) MK / orient (Q t.1) (Q t.2.1) (Q t.2.2)
  have hμ1 : 0 ≤ μ1 := div_nonneg hMK_in.1 hpos_t.le
  have hμ2 : 0 ≤ μ2 := div_nonneg hMK_in.2.1 hpos_t.le
  have hμ3 : 0 ≤ μ3 := div_nonneg hMK_in.2.2 hpos_t.le
  have hμ_sum : μ1 + μ2 + μ3 = 1 := by
    dsimp [μ1, μ2, μ3]; rw [← add_div, ← add_div, orient_bary_sum, div_self hpos_t.ne']
  have hMK_bary : MK.1 = μ1 * (Q t.1).1 + μ2 * (Q t.2.1).1 + μ3 * (Q t.2.2).1 ∧
      MK.2 = μ1 * (Q t.1).2 + μ2 * (Q t.2.1).2 + μ3 * (Q t.2.2).2 := by
    have hcram := orient_cramer (Q t.1) (Q t.2.1) (Q t.2.2) MK
    dsimp [μ1, μ2, μ3]; constructor
    · field_simp [hpos_t.ne']; linarith [hcram.1]
    · field_simp [hpos_t.ne']; linarith [hcram.2]
  have hL_MK : L MK = μ1 * L (Q t.1) + μ2 * L (Q t.2.1) + μ3 * L (Q t.2.2) := by
    dsimp [L]; rw [hMK_bary.1, hMK_bary.2]
    linear_combination (M.t / cosh (d / 2)) * hμ_sum
  have hP_MK : planeVal (Q t.1) (Q t.2.1) (Q t.2.2) (z t.1) (z t.2.1) (z t.2.2) MK =
      μ1 * z t.1 + μ2 * z t.2.1 + μ3 * z t.2.2 := by
    dsimp [planeVal, μ1, μ2, μ3]; ring
  have hP_le_L : planeVal (Q t.1) (Q t.2.1) (Q t.2.2) (z t.1) (z t.2.1) (z t.2.2) MK ≤ L MK := by
    dsimp [MK]; rw [planeVal_convex]
    have hL_conv : L ((1 - lam) * (Q i).1 + lam * (Q j).1, (1 - lam) * (Q i).2 + lam * (Q j).2) =
        (1 - lam) * L (Q i) + lam * L (Q j) := by dsimp [L]; ring
    rw [hL_conv, hLi, hLj]
    exact add_le_add (mul_le_mul_of_nonneg_left (hdel t htD i) (by linarith))
      (mul_le_mul_of_nonneg_left (hdel t htD j) hlam0.le)
  -- Therefore μ1 * (z t.1 - L(Q t.1)) + μ2 * (z t.2.1 - L(Q t.2.1)) + μ3 * (z t.2.2 - L(Q t.2.2)) ≤ 0
  have hzero_sum : μ1 * (z t.1 - L (Q t.1)) + μ2 * (z t.2.1 - L (Q t.2.1)) +
      μ3 * (z t.2.2 - L (Q t.2.2)) = 0 := by
    have h1 : 0 ≤ μ1 * (z t.1 - L (Q t.1)) := mul_nonneg hμ1 (sub_nonneg.mpr (hLk_le t.1))
    have h2 : 0 ≤ μ2 * (z t.2.1 - L (Q t.2.1)) := mul_nonneg hμ2 (sub_nonneg.mpr (hLk_le t.2.1))
    have h3 : 0 ≤ μ3 * (z t.2.2 - L (Q t.2.2)) := mul_nonneg hμ3 (sub_nonneg.mpr (hLk_le t.2.2))
    linarith [hL_MK, hP_MK, hP_le_L]
  have hmem_ij : ∀ (μ : ℝ) (v : Fin n), 0 < μ → μ * (z v - L (Q v)) = 0 → v = i ∨ v = j := by
    intro μ v hμ_pos hmul0
    have hzeq : z v = L (Q v) := by linarith [(mul_eq_zero.mp hmul0).resolve_left hμ_pos.ne']
    by_contra hnot; push Not at hnot
    linarith [hLk_lt v hnot.1 hnot.2]
  have hm1 : μ1 * (z t.1 - L (Q t.1)) = 0 := by
    have h1 := mul_nonneg hμ1 (sub_nonneg.mpr (hLk_le t.1))
    have h2 := mul_nonneg hμ2 (sub_nonneg.mpr (hLk_le t.2.1))
    have h3 := mul_nonneg hμ3 (sub_nonneg.mpr (hLk_le t.2.2))
    linarith
  have hm2 : μ2 * (z t.2.1 - L (Q t.2.1)) = 0 := by
    have h1 := mul_nonneg hμ1 (sub_nonneg.mpr (hLk_le t.1))
    have h2 := mul_nonneg hμ2 (sub_nonneg.mpr (hLk_le t.2.1))
    have h3 := mul_nonneg hμ3 (sub_nonneg.mpr (hLk_le t.2.2))
    linarith
  have hm3 : μ3 * (z t.2.2 - L (Q t.2.2)) = 0 := by
    have h1 := mul_nonneg hμ1 (sub_nonneg.mpr (hLk_le t.1))
    have h2 := mul_nonneg hμ2 (sub_nonneg.mpr (hLk_le t.2.1))
    have h3 := mul_nonneg hμ3 (sub_nonneg.mpr (hLk_le t.2.2))
    linarith
  -- Q i ≠ Q j (since mink (p i) (p j) = cosh d > 1)
  have hQij_ne : Q i ≠ Q j := by
    intro h
    have hp_ne : p i ≠ p j := by
      intro heq; rw [heq, hmjj] at hcontact
      have : 1 < cosh d := one_lt_cosh.mpr hd.ne'; linarith
    -- klein_injective on 2 points
    have hi := hp i; have hj := hp j
    have hx : (p i).x * (p j).t = (p j).x * (p i).t := (div_eq_div_iff hti.ne' htj.ne').mp (congrArg Prod.fst h)
    have hy : (p i).y * (p j).t = (p j).y * (p i).t := (div_eq_div_iff hti.ne' htj.ne').mp (congrArg Prod.snd h)
    have ht_sq : (p i).t ^ 2 = (p j).t ^ 2 := by
      have ei := hi.2; have ej := hj.2
      have h1 : (p j).t ^ 2 * ((p i).t ^ 2 - (p i).x ^ 2 - (p i).y ^ 2) =
          (p i).t ^ 2 * ((p j).t ^ 2 - (p j).x ^ 2 - (p j).y ^ 2) := by
        linear_combination -((p i).x * (p j).t + (p j).x * (p i).t) * hx -
          ((p i).y * (p j).t + (p j).y * (p i).t) * hy
      rw [ei, ej, mul_one, mul_one] at h1; exact h1.symm
    have ht_eq : (p i).t = (p j).t := by nlinarith only [ht_sq, hti, htj]
    have hx_eq : (p i).x = (p j).x := by rw [ht_eq] at hx; exact mul_right_cancel₀ htj.ne' hx
    have hy_eq : (p i).y = (p j).y := by rw [ht_eq] at hy; exact mul_right_cancel₀ htj.ne' hy
    exact hp_ne (by cases pi : p i; cases pj : p j; simp only [pi, pj] at hx_eq hy_eq ht_eq; subst hx_eq; subst hy_eq; subst ht_eq; rfl)
  have hMK_ne_Qi : MK ≠ Q i := fun h => hQij_ne (Prod.ext
    (by have := congrArg Prod.fst h; dsimp [MK] at this; nlinarith only [this, hlam0])
    (by have := congrArg Prod.snd h; dsimp [MK] at this; nlinarith only [this, hlam0]))
  have hMK_ne_Qj : MK ≠ Q j := fun h => hQij_ne (Prod.ext
    (by have := congrArg Prod.fst h; dsimp [MK] at this; nlinarith only [this, hlam1])
    (by have := congrArg Prod.snd h; dsimp [MK] at this; nlinarith only [this, hlam1]))
  -- At least two of μ1, μ2, μ3 must be > 0, giving distinct vertices of t in {i, j}!
  have htv_ne12 : t.1 ≠ t.2.1 := hcan.1.ne
  have htv_ne13 : t.1 ≠ t.2.2 := hcan.2.1.ne
  have htv_ne23 : t.2.1 ≠ t.2.2 := fun h => by rw [h, orient_self_right] at hpos_t; linarith
  refine Finset.mem_biUnion.mpr ⟨t, htD, ?_⟩
  dsimp [triEdges]; simp only [Finset.mem_insert, Finset.mem_singleton]
  have hnot_one : ∀ (v : Fin n), MK ≠ Q v → ¬ (v = i ∨ v = j) → True := fun _ _ _ => trivial
  by_cases h1 : 0 < μ1
  · rcases hmem_ij μ1 t.1 h1 hm1 with hv1 | hv1
    · by_cases h2 : 0 < μ2
      · rcases hmem_ij μ2 t.2.1 h2 hm2 with hv2 | hv2
        · exact (htv_ne12 (hv1.trans hv2.symm)).elim
        · left; rw [hv1, hv2]
      · by_cases h3 : 0 < μ3
        · rcases hmem_ij μ3 t.2.2 h3 hm3 with hv3 | hv3
          · exact (htv_ne13 (hv1.trans hv3.symm)).elim
          · right; right; rw [hv1, hv3, mkEdge_symm]
        · exfalso
          have hμ20 : μ2 = 0 := le_antisymm (not_lt.mp h2) hμ2
          have hμ30 : μ3 = 0 := le_antisymm (not_lt.mp h3) hμ3
          have hμ11 : μ1 = 1 := by linarith
          exact hMK_ne_Qi (Prod.ext (by rw [hMK_bary.1, hμ11, hμ20, hμ30, hv1]; ring)
                                    (by rw [hMK_bary.2, hμ11, hμ20, hμ30, hv1]; ring))
    · by_cases h2 : 0 < μ2
      · rcases hmem_ij μ2 t.2.1 h2 hm2 with hv2 | hv2
        · left; rw [hv1, hv2, mkEdge_symm]
        · exact (htv_ne12 (hv1.trans hv2.symm)).elim
      · by_cases h3 : 0 < μ3
        · rcases hmem_ij μ3 t.2.2 h3 hm3 with hv3 | hv3
          · right; right; rw [hv1, hv3]
          · exact (htv_ne13 (hv1.trans hv3.symm)).elim
        · exfalso
          have hμ20 : μ2 = 0 := le_antisymm (not_lt.mp h2) hμ2
          have hμ30 : μ3 = 0 := le_antisymm (not_lt.mp h3) hμ3
          have hμ11 : μ1 = 1 := by linarith
          exact hMK_ne_Qj (Prod.ext (by rw [hMK_bary.1, hμ11, hμ20, hμ30, hv1]; ring)
                                    (by rw [hMK_bary.2, hμ11, hμ20, hμ30, hv1]; ring))
  · have hμ10 : μ1 = 0 := le_antisymm (not_lt.mp h1) hμ1
    have h2 : 0 < μ2 := by
      by_contra h2; have hμ20 : μ2 = 0 := le_antisymm (not_lt.mp h2) hμ2
      have hμ31 : μ3 = 1 := by linarith
      rcases hmem_ij μ3 t.2.2 (by linarith) hm3 with hv3 | hv3
      · exact hMK_ne_Qi (Prod.ext (by rw [hMK_bary.1, hμ10, hμ20, hμ31, hv3]; ring)
                                  (by rw [hMK_bary.2, hμ10, hμ20, hμ31, hv3]; ring))
      · exact hMK_ne_Qj (Prod.ext (by rw [hMK_bary.1, hμ10, hμ20, hμ31, hv3]; ring)
                                  (by rw [hMK_bary.2, hμ10, hμ20, hμ31, hv3]; ring))
    have h3 : 0 < μ3 := by
      by_contra h3; have hμ30 : μ3 = 0 := le_antisymm (not_lt.mp h3) hμ3
      have hμ21 : μ2 = 1 := by linarith
      rcases hmem_ij μ2 t.2.1 (by linarith) hm2 with hv2 | hv2
      · exact hMK_ne_Qi (Prod.ext (by rw [hMK_bary.1, hμ10, hμ21, hμ30, hv2]; ring)
                                  (by rw [hMK_bary.2, hμ10, hμ21, hμ30, hv2]; ring))
      · exact hMK_ne_Qj (Prod.ext (by rw [hMK_bary.1, hμ10, hμ21, hμ30, hv2]; ring)
                                  (by rw [hMK_bary.2, hμ10, hμ21, hμ30, hv2]; ring))
    rcases hmem_ij μ2 t.2.1 h2 hm2 with hv2 | hv2 <;> rcases hmem_ij μ3 t.2.2 h3 hm3 with hv3 | hv3
    · exact (htv_ne23 (hv2.trans hv3.symm)).elim
    · right; left; rw [hv2, hv3]
    · right; left; rw [hv2, hv3, mkEdge_symm]
    · exact (htv_ne23 (hv2.trans hv3.symm)).elim

/-! ### Part 6A: F₂ chain complex exactness and interior triangulation extraction -/

/-- Rank-nullity via fiber cardinality for any additive group homomorphism between finite types. -/
lemma addHom_card_eq_image_mul_ker {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (f : A →+ B) :
    Fintype.card A = (Finset.univ.image f).card * (Finset.univ.filter (fun a => f a = 0)).card := by
  have hfib : ∀ b ∈ Finset.univ.image f,
      (Finset.univ.filter (fun a => f a = b)).card = (Finset.univ.filter (fun a => f a = 0)).card := by
    intro b hb
    obtain ⟨a₀, _, rfl⟩ := Finset.mem_image.mp hb
    refine Finset.card_bij (fun a _ => a - a₀) ?_ ?_ ?_
    · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rw [map_sub, ha, sub_self]
    · intro a₁ _ a₂ _ h; exact sub_left_injective h
    · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨x + a₀, ?_, add_sub_cancel_right x a₀⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_add, hx, zero_add]
  calc Fintype.card A = (Finset.univ : Finset A).card := rfl
    _ = ∑ b ∈ Finset.univ.image f, (Finset.univ.filter (fun a => f a = b)).card := by
          rw [Finset.card_eq_sum_card_fiberwise (fun a _ => Finset.mem_image_of_mem f (Finset.mem_univ a))]
    _ = ∑ _b ∈ Finset.univ.image f, (Finset.univ.filter (fun a => f a = 0)).card :=
          Finset.sum_congr rfl hfib
    _ = (Finset.univ.image f).card * (Finset.univ.filter (fun a => f a = 0)).card := by
          rw [Finset.sum_const, smul_eq_mul]

/-- Contact graph adjacency and canonical edge set. -/
def adjG {n : ℕ} (p : Fin n → Vec3) (d : ℝ) (i j : Fin n) : Prop :=
  i ≠ j ∧ mink (p i) (p j) = cosh d

def twoConn {n : ℕ} (p : Fin n → Vec3) (d : ℝ) : Prop :=
  3 ≤ n ∧ ∀ w u v : Fin n, u ≠ w → v ≠ w →
    Relation.ReflTransGen (fun a b => a ≠ w ∧ b ≠ w ∧ adjG p d a b) u v

noncomputable def edgesG {n : ℕ} (p : Fin n → Vec3) (d : ℝ) : Finset (Fin n × Fin n) :=
  by classical exact (Finset.univ.product Finset.univ).filter (fun e => e.1 < e.2 ∧ mink (p e.1) (p e.2) = cosh d)

lemma mem_edgesG {n : ℕ} {p : Fin n → Vec3} {d : ℝ} {e : Fin n × Fin n} :
    e ∈ edgesG p d ↔ e.1 < e.2 ∧ mink (p e.1) (p e.2) = cosh d := by
  classical
  simp [edgesG]

lemma mkEdge_mem_edgesG {n : ℕ} {p : Fin n → Vec3} {d : ℝ} {u v : Fin n} :
    mkEdge u v ∈ edgesG p d ↔ adjG p d u v := by
  rw [mem_edgesG]; dsimp [mkEdge, adjG]
  split_ifs with h
  · constructor
    · rintro ⟨hlt, hm⟩; exact ⟨hlt.ne, hm⟩
    · rintro ⟨hne, hm⟩; exact ⟨lt_of_le_of_ne h hne, hm⟩
  · push Not at h
    have hsym : mink (p v) (p u) = mink (p u) (p v) := by dsimp [mink]; ring
    constructor
    · rintro ⟨_, hm⟩; exact ⟨h.ne', hsym ▸ hm⟩
    · rintro ⟨_, hm⟩; exact ⟨h, hsym.trans hm⟩

/-- A 2-connected contact graph on n ≥ 3 vertices cannot have all points collinear. -/
lemma noncollinear_of_twoConn {n : ℕ} {d : ℝ} (hd : 0 < d) {p : Fin n → Vec3}
    (hp : ∀ i, isHPoint (p i)) (hsep : ∀ i j : Fin n, i ≠ j → cosh d ≤ mink (p i) (p j))
    (h2 : twoConn p d) :
    ∃ i j k : Fin n, det3 (p i) (p j) (p k) ≠ 0 := by
  have hn : 3 ≤ n := h2.1
  have hp_inj : Function.Injective p := by
    intro i j hij; by_contra hne
    have h1 := hsep i j hne; rw [hij] at h1
    have h2' : mink (p j) (p j) = 1 := by dsimp [mink]; linear_combination (hp j).2
    have h3 : 1 < cosh d := one_lt_cosh.mpr hd.ne'; linarith
  let Q : Fin n → ℝ × ℝ := fun i => klein (p i)
  have hQ_inj : Function.Injective Q := klein_injective hp hp_inj
  by_contra hall; push Not at hall
  have hor0 : ∀ i j k : Fin n, orient (Q i) (Q j) (Q k) = 0 := fun i j k => by
    dsimp [Q]; rw [orient_klein (hp i) (hp j) (hp k), hall i j k, zero_div]
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01_ne : Q i0 ≠ Q i1 := fun h => by
    have := hQ_inj h; simp only [i0, i1, Fin.ext_iff] at this; omega
  -- Parameterize every Q v along the line through Q i0 and Q i1
  let param : Fin n → ℝ := fun v =>
    if (Q i1).1 - (Q i0).1 ≠ 0 then ((Q v).1 - (Q i0).1) / ((Q i1).1 - (Q i0).1)
    else ((Q v).2 - (Q i0).2) / ((Q i1).2 - (Q i0).2)
  have hparam_eq : ∀ v : Fin n,
      (Q v).1 - (Q i0).1 = param v * ((Q i1).1 - (Q i0).1) ∧
      (Q v).2 - (Q i0).2 = param v * ((Q i1).2 - (Q i0).2) := by
    intro v
    obtain ⟨t, hx, hy⟩ := collinear_ratio h01_ne (hor0 i0 i1 v)
    have h1 : (Q v).1 - (Q i0).1 = (t + 1) * ((Q i1).1 - (Q i0).1) := by linarith
    have h2' : (Q v).2 - (Q i0).2 = (t + 1) * ((Q i1).2 - (Q i0).2) := by linarith
    by_cases hdx : (Q i1).1 - (Q i0).1 ≠ 0
    · have hpv : param v = t + 1 := by
        dsimp [param]; rw [if_pos hdx, h1, mul_div_cancel_right₀ _ hdx]
      rw [hpv]; exact ⟨h1, h2'⟩
    · have hdx0 : (Q i1).1 - (Q i0).1 = 0 := not_not.mp hdx
      have hdy : (Q i1).2 - (Q i0).2 ≠ 0 := fun h => h01_ne (Prod.ext (by linarith) (by linarith))
      have hpv : param v = t + 1 := by
        dsimp [param]; rw [if_neg hdx, h2', mul_div_cancel_right₀ _ hdy]
      rw [hpv]; exact ⟨h1, h2'⟩
  -- Pick u minimizing param
  obtain ⟨u, _, hu_min⟩ := Finset.exists_min_image Finset.univ param
    (Finset.univ_nonempty_iff.mpr ⟨i0⟩)
  -- In a 2-connected graph on n ≥ 3 vertices, u has at least 2 distinct neighbors v1 ≠ v2!
  have hdeg2 : ∃ v1 v2 : Fin n, v1 ≠ v2 ∧ adjG p d u v1 ∧ adjG p d u v2 := by
    have hnbr : ∀ w : Fin n, w ≠ u → ∃ v : Fin n, v ≠ w ∧ adjG p d u v := by
      intro w hwu
      obtain ⟨z, hzu, hzw⟩ : ∃ z : Fin n, z ≠ u ∧ z ≠ w := by
        have hcard : (Finset.univ.erase u |>.erase w).card ≥ 1 := by
          have h1 := Finset.card_erase_add_one (Finset.mem_univ u)
          have h2' : w ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩
          have h3 := Finset.card_erase_add_one h2'
          simp only [Finset.card_univ, Fintype.card_fin] at h1; omega
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hcard)
        obtain ⟨hzw, hz'⟩ := Finset.mem_erase.mp hz
        exact ⟨z, (Finset.mem_erase.mp hz').1, hzw⟩
      have hpath := h2.2 w u z hwu.symm hzw
      cases hpath using Relation.ReflTransGen.head_induction_on with
      | refl => exact (hzu rfl).elim
      | head hstep _ => exact ⟨_, hstep.2.1, hstep.2.2⟩
    obtain ⟨w0, hw0⟩ : ∃ w0 : Fin n, w0 ≠ u := by
      by_cases h : u = i0
      · exact ⟨i1, fun h1 => h01_ne (congrArg Q (h.symm.trans h1.symm))⟩
      · exact ⟨i0, Ne.symm h⟩
    obtain ⟨v1, _, hv1⟩ := hnbr w0 hw0
    obtain ⟨v2, hv2_ne, hv2⟩ := hnbr v1 hv1.1.symm
    exact ⟨v1, v2, hv2_ne.symm, hv1, hv2⟩
  obtain ⟨v1, v2, hv12, hadj1, hadj2⟩ := hdeg2
  -- Boost p u to (0, 0, 1): both boost (p u) (p v1) and boost (p u) (p v2) have t = cosh d and are collinear with (0,0,1)!
  let b1 := boost (p u) (p v1)
  let b2 := boost (p u) (p v2)
  have hb1 : isHPoint b1 := isHPoint_boost (hp u) (hp v1)
  have hb2 : isHPoint b2 := isHPoint_boost (hp u) (hp v2)
  have hb1t : b1.t = cosh d := by
    have h1 := mink_boost (hp u) (p u) (p v1); rw [boost_self (hp u), hadj1.2] at h1
    change mink ⟨0, 0, 1⟩ b1 = cosh d at h1
    dsimp [mink] at h1; linarith
  have hb2t : b2.t = cosh d := by
    have h1 := mink_boost (hp u) (p u) (p v2); rw [boost_self (hp u), hadj2.2] at h1
    change mink ⟨0, 0, 1⟩ b2 = cosh d at h1
    dsimp [mink] at h1; linarith
  have hdet0 : b1.x * b2.y - b1.y * b2.x = 0 := by
    have := det3_boost (hp u) (p u) (p v1) (p v2)
    rw [boost_self (hp u), hall u v1 v2] at this
    dsimp [det3] at this; linarith
  have hnorm1 : b1.x ^ 2 + b1.y ^ 2 = sinh d ^ 2 := by
    have := hb1.2; rw [hb1t] at this; linarith [cosh_sq_sub_sinh_sq d]
  have hnorm2 : b2.x ^ 2 + b2.y ^ 2 = sinh d ^ 2 := by
    have := hb2.2; rw [hb2t] at this; linarith [cosh_sq_sub_sinh_sq d]
  have hdot_sq : (b1.x * b2.x + b1.y * b2.y) ^ 2 = sinh d ^ 4 := by
    have hid : (b1.x * b2.x + b1.y * b2.y) ^ 2 + (b1.x * b2.y - b1.y * b2.x) ^ 2 =
        (b1.x ^ 2 + b1.y ^ 2) * (b2.x ^ 2 + b2.y ^ 2) := by ring
    rw [hdet0, hnorm1, hnorm2] at hid; linarith
  have hsinh_pos : 0 < sinh d := sinh_pos_iff.mpr hd
  -- Could b1 = b2? No, since v1 ≠ v2! So b1.x * b2.x + b1.y * b2.y = -sinh d ^ 2, meaning b2 = (-b1.x, -b1.y, b1.t)!
  have hb12_opp : b1.x + b2.x = 0 ∧ b1.y + b2.y = 0 := by
    have hdot_cases : b1.x * b2.x + b1.y * b2.y = sinh d ^ 2 ∨ b1.x * b2.x + b1.y * b2.y = -sinh d ^ 2 := by
      have : (b1.x * b2.x + b1.y * b2.y - sinh d ^ 2) * (b1.x * b2.x + b1.y * b2.y + sinh d ^ 2) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
    rcases hdot_cases with hpos | hneg
    · exfalso
      have hsq : (b1.x - b2.x) ^ 2 + (b1.y - b2.y) ^ 2 = 0 := by linarith [hnorm1, hnorm2, hpos]
      have hx : b1.x = b2.x := by nlinarith [sq_nonneg (b1.x - b2.x), sq_nonneg (b1.y - b2.y)]
      have hy : b1.y = b2.y := by nlinarith [sq_nonneg (b1.x - b2.x), sq_nonneg (b1.y - b2.y)]
      have hm : mink b1 b2 = 1 := by
        dsimp [mink]; rw [hb1t, hb2t, ← hx, ← hy]
        have := hb1.2; rw [hb1t] at this; linarith
      rw [mink_boost (hp u)] at hm
      exact hv12 (hp_inj ((mink_eq_one_iff (hp v1) (hp v2)).mp hm))
    · have hsq : (b1.x + b2.x) ^ 2 + (b1.y + b2.y) ^ 2 = 0 := by linarith [hnorm1, hnorm2, hneg]
      exact ⟨by nlinarith [sq_nonneg (b1.x + b2.x), sq_nonneg (b1.y + b2.y)],
             by nlinarith [sq_nonneg (b1.x + b2.x), sq_nonneg (b1.y + b2.y)]⟩
  -- Therefore b1 + b2 = (2 * cosh d) * (0,0,1), hence p v1 + p v2 = (2 * cosh d) * p u!
  have hmid : (p v1).x + (p v2).x = 2 * cosh d * (p u).x ∧
      (p v1).y + (p v2).y = 2 * cosh d * (p u).y ∧
      (p v1).t + (p v2).t = 2 * cosh d * (p u).t := by
    -- Check by taking mink with any basis vector? Even simpler: mink (p v1 + p v2 - 2 cosh d * p u) with itself is 0, wait:
    -- boost is invertible! Even simpler: mink (b1 + b2 - 2 cosh d * (0,0,1)) = 0!
    -- Wait: check mink (p v1) (p v2) = cosh (2 d) = 2 cosh^2 d - 1, and mink (p v1 + p v2) (p u) = 2 cosh d,
    -- and mink (p v1 + p v2) (p v1 + p v2) = 2 + 2 * mink (p v1) (p v2) = 4 cosh^2 d!
    -- So (p v1 + p v2) / (2 cosh d) is an isHPoint with mink against p u equal to 1, hence EQUALS p u!!
    have hmv12 : mink (p v1) (p v2) = 2 * cosh d ^ 2 - 1 := by
      have hm := mink_boost (hp u) (p v1) (p v2)
      rw [← hm]; dsimp [mink]; rw [hb1t, hb2t]
      have hx : b2.x = -b1.x := by linarith [hb12_opp.1]
      have hy : b2.y = -b1.y := by linarith [hb12_opp.2]
      rw [hx, hy]; linarith [hnorm1, cosh_sq_sub_sinh_sq d]
    have hc_pos : 0 < cosh d := cosh_pos d
    let M : Vec3 := ⟨((p v1).x + (p v2).x) / (2 * cosh d),
                     ((p v1).y + (p v2).y) / (2 * cosh d),
                     ((p v1).t + (p v2).t) / (2 * cosh d)⟩
    have hM_eq : M.t ^ 2 - M.x ^ 2 - M.y ^ 2 = 1 := by
      dsimp [M]; field_simp [hc_pos.ne']
      have e1 := (hp v1).2; have e2 := (hp v2).2
      dsimp [mink] at hmv12; linear_combination e1 + e2 + 2 * hmv12
    have hM_pt : isHPoint M := by
      refine ⟨?_, hM_eq⟩
      have h1 := (hp v1).1; have h2' := (hp v2).1
      have hMt_pos : 0 < M.t := by dsimp [M]; exact div_pos (by linarith) (by positivity)
      have h1' : 1 ≤ M.t ^ 2 := by nlinarith [sq_nonneg M.x, sq_nonneg M.y, hM_eq]
      nlinarith [sq_nonneg (M.t - 1), hMt_pos, h1']
    have hMu : mink M (p u) = 1 := by
      have : mink M (p u) = (mink (p u) (p v1) + mink (p u) (p v2)) / (2 * cosh d) := by
        dsimp [mink, M]; ring
      rw [this, hadj1.2, hadj2.2]; field_simp [hc_pos.ne']; ring
    have hMeq : M = p u := (mink_eq_one_iff hM_pt (hp u)).mp hMu
    have h2c : (2 * cosh d : ℝ) ≠ 0 := by positivity
    refine ⟨?_, ?_, ?_⟩
    · have hx := congrArg Vec3.x hMeq; dsimp [M] at hx; linarith [(div_eq_iff h2c).mp hx]
    · have hy := congrArg Vec3.y hMeq; dsimp [M] at hy; linarith [(div_eq_iff h2c).mp hy]
    · have ht := congrArg Vec3.t hMeq; dsimp [M] at ht; linarith [(div_eq_iff h2c).mp ht]
  -- Therefore Q u is a STRICT convex combination of Q v1 and Q v2, contradicting minimality of param u!
  have ht1 : 0 < (p v1).t := by linarith [(hp v1).1]
  have ht2 : 0 < (p v2).t := by linarith [(hp v2).1]
  have htu : 0 < (p u).t := by linarith [(hp u).1]
  have hc_pos : 0 < cosh d := cosh_pos d
  have hQu_x : ((p v1).t + (p v2).t) * (Q u).1 = (p v1).t * (Q v1).1 + (p v2).t * (Q v2).1 := by
    dsimp [Q, klein]
    rw [mul_div_cancel₀ _ ht1.ne', mul_div_cancel₀ _ ht2.ne', hmid.2.2, hmid.1]
    field_simp [htu.ne']
  have hQu_y : ((p v1).t + (p v2).t) * (Q u).2 = (p v1).t * (Q v1).2 + (p v2).t * (Q v2).2 := by
    dsimp [Q, klein]
    rw [mul_div_cancel₀ _ ht1.ne', mul_div_cancel₀ _ ht2.ne', hmid.2.2, hmid.2.1]
    field_simp [htu.ne']
  have hp_comb : ((p v1).t + (p v2).t) * param u = (p v1).t * param v1 + (p v2).t * param v2 := by
    have hu := hparam_eq u; have h1 := hparam_eq v1; have h2' := hparam_eq v2
    by_cases hdx : (Q i1).1 - (Q i0).1 ≠ 0
    · have hlin : (((p v1).t + (p v2).t) * param u - ((p v1).t * param v1 + (p v2).t * param v2)) *
          ((Q i1).1 - (Q i0).1) = 0 := by
        linear_combination ((p v1).t + (p v2).t) * (-hu.1) + (p v1).t * h1.1 + (p v2).t * h2'.1 + hQu_x
      linarith [(mul_eq_zero.mp hlin).resolve_right hdx]
    · push Not at hdx
      have hdy : (Q i1).2 - (Q i0).2 ≠ 0 := fun h => h01_ne (Prod.ext (by linarith) (by linarith))
      have hlin : (((p v1).t + (p v2).t) * param u - ((p v1).t * param v1 + (p v2).t * param v2)) *
          ((Q i1).2 - (Q i0).2) = 0 := by
        linear_combination ((p v1).t + (p v2).t) * (-hu.2) + (p v1).t * h1.2 + (p v2).t * h2'.2 + hQu_y
      linarith [(mul_eq_zero.mp hlin).resolve_right hdy]
  have hle1 : param u ≤ param v1 := hu_min v1 (Finset.mem_univ _)
  have hle2 : param u ≤ param v2 := hu_min v2 (Finset.mem_univ _)
  have hpeq1 : param v1 = param u := by nlinarith only [hp_comb, ht1, ht2, hle1, hle2]
  have hQv1 : Q v1 = Q u := Prod.ext
    (by have h1 := (hparam_eq v1).1; rw [hpeq1] at h1; linarith [(hparam_eq u).1])
    (by have h1 := (hparam_eq v1).2; rw [hpeq1] at h1; linarith [(hparam_eq u).2])
  exact hadj1.1 (hQ_inj hQv1).symm

/-- Every ValidTri has at least one hull edge. -/
lemma hullDirEdges_nonempty {n : ℕ} (hn : 3 ≤ n) {Q : Fin n → ℝ × ℝ} (D : ValidTri Q) :
    (hullDirEdges D.tris).Nonempty := by
  obtain ⟨t0, ht0, _⟩ := D.cover (Q ⟨0, by omega⟩) (mem_inConv_pt Q _)
  have hcan0 := D.canon t0 ht0
  let X0 : ℝ × ℝ := (((Q t0.1).1 + (Q t0.2.1).1 + (Q t0.2.2).1) / 3,
                      ((Q t0.1).2 + (Q t0.2.1).2 + (Q t0.2.2).2) / 3)
  have hX0_open : X0 ∈ triOpen Q t0 := by
    rw [triOpen_iff_edges]
    have e1 : orient (Q t0.1) (Q t0.2.1) X0 = orient (Q t0.1) (Q t0.2.1) (Q t0.2.2) / 3 := by dsimp [orient, X0]; ring
    have e2 : orient (Q t0.2.1) (Q t0.2.2) X0 = orient (Q t0.1) (Q t0.2.1) (Q t0.2.2) / 3 := by dsimp [orient, X0]; ring
    have e3 : orient (Q t0.2.2) (Q t0.1) X0 = orient (Q t0.1) (Q t0.2.1) (Q t0.2.2) / 3 := by dsimp [orient, X0]; ring
    exact ⟨by linarith [hcan0.2.2], by linarith [hcan0.2.2], by linarith [hcan0.2.2]⟩
  obtain ⟨im, _, him⟩ := Finset.exists_max_image Finset.univ (fun i : Fin n => (Q i).1)
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
  let X1 : ℝ × ℝ := ((Q im).1 + 1, 0)
  have hX1_not_conv : ¬ inConv Q X1 := by
    rintro ⟨c, hc0, hc1, hcx, _⟩
    have hle : ∑ i : Fin n, c i * (Q i).1 ≤ (Q im).1 := by
      calc ∑ i : Fin n, c i * (Q i).1 ≤ ∑ i : Fin n, c i * (Q im).1 :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (him i (Finset.mem_univ _)) (hc0 i)
        _ = (∑ i : Fin n, c i) * (Q im).1 := (Finset.sum_mul _ _ _).symm
        _ = (Q im).1 := by rw [hc1, one_mul]
    dsimp [X1] at hcx; linarith
  have hX0_ne_X1 : X0 ≠ X1 := fun h => hX1_not_conv (h ▸ triClosed_subset_inConv hcan0.2.2
    (triClosed_iff_edges.mpr (by have := triOpen_iff_edges.mp hX0_open; exact ⟨this.1.le, this.2.1.le, this.2.2.le⟩)))
  have hX1_ne : ∀ v : Fin n, Q v ≠ X1 := fun v h => hX1_not_conv (h ▸ mem_inConv_pt Q v)
  obtain ⟨X0', hX0'_open, _, havoid⟩ := exists_avoiding_pt hX0_open hX0_ne_X1 hX1_ne
    (P := fun _ => True) ⟨1, one_pos, fun _ _ _ => trivial⟩
  have hX0'_cl : X0' ∈ triClosed Q t0 := by
    have := triOpen_iff_edges.mp hX0'_open
    exact triClosed_iff_edges.mpr ⟨this.1.le, this.2.1.le, this.2.2.le⟩
  have hX1_not_tri : ∀ t ∈ D.tris, X1 ∉ triClosed Q t := fun t ht hm =>
    hX1_not_conv (triClosed_subset_inConv (D.canon t ht).2.2 hm)
  obtain ⟨t, u, v, _, _, ht, huv, hnot_opp, _, _, _, _, _, _⟩ :=
    ray_exits_tri_set D D.tris (Finset.Subset.refl _) ⟨t0, ht0, hX0'_cl⟩ hX1_not_tri havoid
  exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨t, ht, huv⟩, hnot_opp⟩⟩

/-- Helper: boundary maps d₂ and d₁ over ZMod 2 for any subset S ⊆ D.tris. -/
def bdMap2 {n : ℕ} (S : Finset (Fin n × Fin n × Fin n)) (E : Finset (Fin n × Fin n)) :
    (S → ZMod 2) →+ (E → ZMod 2) where
  toFun f e := ∑ t : S, if e.1 ∈ triEdges t.1 then f t else 0
  map_zero' := by ext e; simp
  map_add' f g := by ext e; simp only [Pi.add_apply]; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun t _ => by split_ifs <;> simp

lemma bdMap2_apply {n : ℕ} (S : Finset (Fin n × Fin n × Fin n)) (E : Finset (Fin n × Fin n))
    (f : S → ZMod 2) (e : E) :
    bdMap2 S E f e = ∑ t : S, if e.1 ∈ triEdges t.1 then f t else 0 := rfl

def bdMap1 {n : ℕ} (E : Finset (Fin n × Fin n)) :
    (E → ZMod 2) →+ (Fin n → ZMod 2) where
  toFun c v := ∑ e : E, if v = e.1.1 ∨ v = e.1.2 then c e else 0
  map_zero' := by ext v; simp
  map_add' c₁ c₂ := by ext v; simp only [Pi.add_apply]; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun e _ => by split_ifs <;> simp

lemma bdMap1_apply {n : ℕ} (E : Finset (Fin n × Fin n)) (c : E → ZMod 2) (v : Fin n) :
    bdMap1 E c v = ∑ e : E, if v = e.1.1 ∨ v = e.1.2 then c e else 0 := rfl

def sumCoords {n : ℕ} : (Fin n → ZMod 2) →+ ZMod 2 where
  toFun g := ∑ v : Fin n, g v
  map_zero' := by simp
  map_add' g₁ g₂ := by simp [Finset.sum_add_distrib]

lemma sumCoords_apply {n : ℕ} (g : Fin n → ZMod 2) : sumCoords g = ∑ v : Fin n, g v := rfl

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  have : (2 : ZMod 2) = 0 := rfl
  linear_combination a * this

lemma zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  have h1 : a + b + b = b := by rw [h, zero_add]
  rw [add_assoc, zmod2_add_self, add_zero] at h1; exact h1

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  match a with
  | ⟨0, _⟩ => left; rfl
  | ⟨1, _⟩ => right; rfl

lemma triEdges_endpoints_ne {n : ℕ} {Q : Fin n → ℝ × ℝ} {D : ValidTri Q}
    {t : Fin n × Fin n × Fin n} (ht : t ∈ D.tris) {e : Fin n × Fin n} (he : e ∈ triEdges t) :
    e.1 < e.2 := by
  have hcan := D.canon t ht
  have hne23 : t.2.1 ≠ t.2.2 := fun h => by rw [h, orient_self_right] at hcan; linarith [hcan.2.2]
  dsimp [triEdges] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl <;> (dsimp [mkEdge]; split_ifs with h)
  · exact hcan.1
  · exact (h hcan.1.le).elim
  · exact lt_of_le_of_ne h hne23
  · exact lt_of_not_ge h
  · exact (not_lt_of_ge h hcan.2.1).elim
  · exact hcan.2.1

lemma bdMap1_comp_bdMap2 {n : ℕ} {Q : Fin n → ℝ × ℝ} (D : ValidTri Q)
    (S : Finset (Fin n × Fin n × Fin n)) (hS : S ⊆ D.tris)
    (E : Finset (Fin n × Fin n)) (hE : edgesOf S ⊆ E) (f : S → ZMod 2) :
    bdMap1 E (bdMap2 S E f) = 0 := by
  ext v; simp only [Pi.zero_apply, bdMap1_apply, bdMap2_apply]
  -- Swap sum over e and t
  have hswap : (∑ e : E, if v = e.1.1 ∨ v = e.1.2 then ∑ t : S, (if e.1 ∈ triEdges t.1 then f t else 0) else 0) =
      ∑ t : S, ∑ e : E, if (v = e.1.1 ∨ v = e.1.2) ∧ e.1 ∈ triEdges t.1 then f t else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs with hv
    · refine Finset.sum_congr rfl fun t _ => by simp [hv]
    · simp [hv]
  rw [hswap]
  refine Finset.sum_eq_zero fun t _ => ?_
  have hcan := D.canon t.1 (hS t.2)
  have hne12 : t.1.1 ≠ t.1.2.1 := hcan.1.ne
  have hne13 : t.1.1 ≠ t.1.2.2 := hcan.2.1.ne
  have hne23 : t.1.2.1 ≠ t.1.2.2 := fun h => by rw [h, orient_self_right] at hcan; linarith [hcan.2.2]
  -- The 3 edges of t are distinct and all lie in E
  let e1 : Fin n × Fin n := mkEdge t.1.1 t.1.2.1
  let e2 : Fin n × Fin n := mkEdge t.1.2.1 t.1.2.2
  let e3 : Fin n × Fin n := mkEdge t.1.2.2 t.1.1
  have he12 : e1 ≠ e2 := fun h => by
    rw [mkEdge_eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hne12 h1; exact hne13 h1
  have he13 : e1 ≠ e3 := fun h => by
    rw [mkEdge_eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hne13 h1; exact hne23 h2
  have he23 : e2 ≠ e3 := fun h => by
    rw [mkEdge_eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hne23 h1; exact hne12 h1.symm
  have hm1 : e1 ∈ E := hE (Finset.mem_biUnion.mpr ⟨t.1, t.2, by dsimp [triEdges]; simp [e1]⟩)
  have hm2 : e2 ∈ E := hE (Finset.mem_biUnion.mpr ⟨t.1, t.2, by dsimp [triEdges]; simp [e2]⟩)
  have hm3 : e3 ∈ E := hE (Finset.mem_biUnion.mpr ⟨t.1, t.2, by dsimp [triEdges]; simp [e3]⟩)
  have hsum_3 : (∑ e : E, if (v = e.1.1 ∨ v = e.1.2) ∧ e.1 ∈ triEdges t.1 then f t else 0) =
      (if v = e1.1 ∨ v = e1.2 then f t else 0) +
      (if v = e2.1 ∨ v = e2.2 then f t else 0) +
      (if v = e3.1 ∨ v = e3.2 then f t else 0) := by
    let T3 : Finset E := {⟨e1, hm1⟩, ⟨e2, hm2⟩, ⟨e3, hm3⟩}
    have hsub : ∀ e : E, e ∉ T3 →
        (if (v = e.1.1 ∨ v = e.1.2) ∧ e.1 ∈ triEdges t.1 then f t else 0) = 0 := by
      intro e hne; split_ifs with h
      · exfalso; apply hne
        dsimp [triEdges] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h.2 with h1 | h1 | h1 <;> simp only [T3, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
        · left; exact h1
        · right; left; exact h1
        · right; right; exact h1
      · rfl
    rw [← Finset.sum_subset (Finset.subset_univ T3) (fun e _ hne => hsub e hne)]
    have h12 : (⟨e1, hm1⟩ : E) ≠ ⟨e2, hm2⟩ := fun h => he12 (congrArg Subtype.val h)
    have h13 : (⟨e1, hm1⟩ : E) ≠ ⟨e3, hm3⟩ := fun h => he13 (congrArg Subtype.val h)
    have h23 : (⟨e2, hm2⟩ : E) ≠ ⟨e3, hm3⟩ := fun h => he23 (congrArg Subtype.val h)
    have hne1 : (⟨e1, hm1⟩ : E) ∉ ({⟨e2, hm2⟩, ⟨e3, hm3⟩} : Finset E) := by simp [h12, h13]
    have hne2 : (⟨e2, hm2⟩ : E) ∉ ({⟨e3, hm3⟩} : Finset E) := by simp [h23]
    dsimp [T3]; rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton]
    have ht1 : e1 ∈ triEdges t.1 := by dsimp [triEdges, e1]; simp
    have ht2 : e2 ∈ triEdges t.1 := by dsimp [triEdges, e2]; simp
    have ht3 : e3 ∈ triEdges t.1 := by dsimp [triEdges, e3]; simp
    simp [ht1, ht2, ht3, add_assoc]
  rw [hsum_3]
  have hv_iff : ∀ a b : Fin n, (v = (mkEdge a b).1 ∨ v = (mkEdge a b).2) ↔ (v = a ∨ v = b) := fun a b => by
    dsimp [mkEdge]; split_ifs <;> tauto
  simp only [e1, e2, e3, hv_iff]
  by_cases h1 : v = t.1.1
  · subst h1; simp [hne12, hne13, zmod2_add_self]
  · by_cases h2 : v = t.1.2.1
    · subst h2; simp [h1, hne23, zmod2_add_self]
    · by_cases h3 : v = t.1.2.2
      · subst h3; simp [h1, h2, zmod2_add_self]
      · simp [h1, h2, h3]

lemma sumCoords_comp_bdMap1 {n : ℕ} {E : Finset (Fin n × Fin n)}
    (hE : ∀ e ∈ E, e.1 ≠ e.2) (c : E → ZMod 2) :
    sumCoords (bdMap1 E c) = 0 := by
  simp only [sumCoords_apply, bdMap1_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ => ?_
  have hne : e.1.1 ≠ e.1.2 := hE e.1 e.2
  let S2 : Finset (Fin n) := {e.1.1, e.1.2}
  rw [← Finset.sum_subset (Finset.subset_univ S2) (fun v _ hv => by
    split_ifs with h
    · exfalso; apply hv; simp only [S2, Finset.mem_insert, Finset.mem_singleton]; exact h
    · rfl)]
  dsimp [S2]; rw [Finset.sum_pair hne]; simp [zmod2_add_self]

/-- Exactness of the ZMod 2 chain complex of a ValidTri when E contains a connected spanning graph. -/
lemma chain_exact_validTri {n : ℕ} (hn : 3 ≤ n) {Q : Fin n → ℝ × ℝ} (D : ValidTri Q)
    (hconn : ∀ u v : Fin n, Relation.ReflTransGen (fun a b => a ≠ b ∧ mkEdge a b ∈ edgesOf D.tris) u v) :
    Function.Injective (bdMap2 D.tris (edgesOf D.tris)) ∧
    ∀ c : edgesOf D.tris → ZMod 2, bdMap1 (edgesOf D.tris) c = 0 →
      ∃ f : D.tris → ZMod 2, bdMap2 D.tris (edgesOf D.tris) f = c := by
  let T := D.tris
  let E := edgesOf T
  -- Helper: if e = mkEdge u v ∈ triEdges t, then (u, v) ∈ triDirEdges t ∨ (v, u) ∈ triDirEdges t
  have hedge_dir : ∀ t ∈ T, ∀ u v : Fin n, mkEdge u v ∈ triEdges t →
      (u, v) ∈ triDirEdges t ∨ (v, u) ∈ triDirEdges t := by
    intro t _ u v hmem
    dsimp [triEdges] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    dsimp [triDirEdges]; simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hmem with h | h | h <;> rw [mkEdge_eq_iff] at h <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; left; exact Prod.ext h1 h2
    · right; left; exact Prod.ext h2 h1
    · left; right; left; exact Prod.ext h1 h2
    · right; right; left; exact Prod.ext h2 h1
    · left; right; right; exact Prod.ext h1 h2
    · right; right; right; exact Prod.ext h2 h1
  -- 1. Injectivity of bdMap2
  have hinj2 : Function.Injective (bdMap2 T E) := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    -- Along dualAdj, f is constant
    have hconst_step : ∀ t₁ : T, ∀ t₂ : T, dualAdj T t₁.1 t₂.1 → f t₁ = f t₂ := by
      intro t₁ t₂ ⟨_, _, d, hd1, hd2⟩
      have he_mem : mkEdge d.1 d.2 ∈ E := by
        refine Finset.mem_biUnion.mpr ⟨t₁.1, t₁.2, ?_⟩
        dsimp [triDirEdges] at hd1; simp only [Finset.mem_insert, Finset.mem_singleton] at hd1
        dsimp [triEdges]; rcases hd1 with h | h | h <;> rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2] <;> simp
      have hne12 : t₁ ≠ t₂ := by
        intro heq; subst heq
        have hcan := D.canon t₁.1 t₁.2
        have hne12' := hcan.1.ne; have hne13' := hcan.2.1.ne
        have hne23' : t₁.1.2.1 ≠ t₁.1.2.2 := fun h => by rw [h, orient_self_right] at hcan; linarith [hcan.2.2]
        dsimp [triDirEdges] at hd1 hd2; simp only [Finset.mem_insert, Finset.mem_singleton] at hd1 hd2
        rcases hd1 with h1 | h1 | h1 <;> rcases hd2 with h2 | h2 | h2 <;>
          simp only [Prod.mk.injEq] at h1 h2 <;> simp_all
      have heval : bdMap2 T E f ⟨mkEdge d.1 d.2, he_mem⟩ = f t₁ + f t₂ := by
        rw [bdMap2_apply, ← Finset.sum_subset (Finset.subset_univ ({t₁, t₂} : Finset T)) (fun t _ ht => by
          dsimp only; split_ifs with hmem_t
          · exfalso; apply ht; simp only [Finset.mem_insert, Finset.mem_singleton]
            rcases hedge_dir t.1 t.2 d.1 d.2 hmem_t with hdir | hdir
            · left; exact Subtype.ext (D.edge_unique d t.1 t.2 t₁.1 t₁.2 hdir hd1)
            · right; exact Subtype.ext (D.edge_unique (d.2, d.1) t.1 t.2 t₂.1 t₂.2 hdir hd2)
          · rfl)]
        rw [Finset.sum_pair hne12]
        have h1 : mkEdge d.1 d.2 ∈ triEdges t₁.1 := by
          dsimp [triDirEdges] at hd1; simp only [Finset.mem_insert, Finset.mem_singleton] at hd1
          dsimp [triEdges]; rcases hd1 with h | h | h <;> rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2] <;> simp
        have h2 : mkEdge d.1 d.2 ∈ triEdges t₂.1 := by
          dsimp [triDirEdges] at hd2; simp only [Finset.mem_insert, Finset.mem_singleton] at hd2
          dsimp [triEdges]; rcases hd2 with h | h | h <;> rw [mkEdge_symm, (Prod.mk.inj h).1, (Prod.mk.inj h).2] <;> simp [mkEdge_symm]
        simp [h1, h2]
      have h0 : bdMap2 T E f ⟨mkEdge d.1 d.2, he_mem⟩ = 0 := congrFun hf _
      rw [heval] at h0; exact zmod2_eq_of_add_eq_zero h0
    have hconst : ∀ t₁ t₂ : T, f t₁ = f t₂ := by
      intro t₁ t₂
      have hpath := D.dual_conn t₁.1 t₁.2 t₂.1 t₂.2
      have haux : ∀ a b, Relation.ReflTransGen (dualAdj T) a b →
          ∀ (ha : a ∈ T) (hb : b ∈ T), f ⟨a, ha⟩ = f ⟨b, hb⟩ := by
        intro a b hp
        induction hp with
        | refl => intro ha hb; rfl
        | tail _ hadj ih => intro ha hb; exact (ih ha hadj.1).trans (hconst_step ⟨_, hadj.1⟩ ⟨_, hb⟩ hadj)
      exact haux t₁.1 t₂.1 hpath t₁.2 t₂.2
    -- Pick a hull edge d ∈ hullDirEdges T, owned by a unique triangle t_h ∈ T
    obtain ⟨d, hd_hull⟩ := hullDirEdges_nonempty hn D
    obtain ⟨hd_dir, hd_nopp⟩ := Finset.mem_filter.mp hd_hull
    obtain ⟨t_h, ht_h, hd_t⟩ := Finset.mem_biUnion.mp hd_dir
    have he_mem : mkEdge d.1 d.2 ∈ E := by
      refine Finset.mem_biUnion.mpr ⟨t_h, ht_h, ?_⟩
      dsimp [triDirEdges] at hd_t; simp only [Finset.mem_insert, Finset.mem_singleton] at hd_t
      dsimp [triEdges]; rcases hd_t with h | h | h <;> rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2] <;> simp
    have hfh0 : f ⟨t_h, ht_h⟩ = 0 := by
      have h0 : bdMap2 T E f ⟨mkEdge d.1 d.2, he_mem⟩ = 0 := congrFun hf _
      rw [bdMap2_apply] at h0
      rw [← Finset.sum_subset (Finset.subset_univ ({⟨t_h, ht_h⟩} : Finset T)) (fun t _ ht => by
        dsimp only; split_ifs with hmem_t
        · exfalso; apply ht; simp only [Finset.mem_singleton]
          rcases hedge_dir t.1 t.2 d.1 d.2 hmem_t with hdir | hdir
          · exact Subtype.ext (D.edge_unique d t.1 t.2 t_h ht_h hdir hd_t)
          · exact (hd_nopp (Finset.mem_biUnion.mpr ⟨t.1, t.2, hdir⟩)).elim
        · rfl)] at h0
      rw [Finset.sum_singleton] at h0
      have h1 : mkEdge d.1 d.2 ∈ triEdges t_h := by
        dsimp [triDirEdges] at hd_t; simp only [Finset.mem_insert, Finset.mem_singleton] at hd_t
        dsimp [triEdges]; rcases hd_t with h | h | h <;> rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2] <;> simp
      simpa [h1] using h0
    ext t; exact (hconst t ⟨t_h, ht_h⟩).trans hfh0
  -- 2. Image of bdMap1 equals ker(sumCoords)
  have hE_ne : ∀ e ∈ E, e.1 ≠ e.2 := fun e he => by
    obtain ⟨t, ht, het⟩ := Finset.mem_biUnion.mp he
    exact (triEdges_endpoints_ne ht het).ne
  have him1_eq : Finset.univ.image (bdMap1 E) = Finset.univ.filter (fun g : Fin n → ZMod 2 => sumCoords g = 0) := by
    ext g; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨c, rfl⟩; exact sumCoords_comp_bdMap1 hE_ne c
    · intro hg
      let v0 : Fin n := ⟨0, by omega⟩
      have hpair : ∀ v : Fin n, ∃ c : E → ZMod 2, bdMap1 E c = Pi.single v0 1 + Pi.single v 1 := by
        intro v
        have hp := hconn v0 v
        induction hp with
        | refl => refine ⟨0, ?_⟩; ext w; simp [zmod2_add_self]
        | @tail a b _ hstep ih =>
          obtain ⟨c, hc⟩ := ih
          let eb : E := ⟨mkEdge a b, hstep.2⟩
          let cb : E → ZMod 2 := fun e => if e = eb then 1 else 0
          have hcb : bdMap1 E cb = Pi.single a 1 + Pi.single b 1 := by
            ext w; rw [bdMap1_apply]
            rw [Finset.sum_eq_single eb (fun e _ he => by dsimp [cb]; simp [he]) (fun h => (h (Finset.mem_univ _)).elim)]
            dsimp [cb]
            have hw_iff : (w = (mkEdge a b).1 ∨ w = (mkEdge a b).2) ↔ (w = a ∨ w = b) := by
              dsimp [mkEdge]; split_ifs <;> tauto
            simp only [eb, hw_iff, ↓reduceIte]
            by_cases ha : w = a
            · subst ha; simp [hstep.1]
            · by_cases hb : w = b
              · subst hb; simp [ha]
              · simp [ha, hb]
          refine ⟨c + cb, ?_⟩
          rw [map_add, hc, hcb]
          ext w; simp only [Pi.add_apply]
          have hcancel : (Pi.single a (1 : ZMod 2) : Fin n → ZMod 2) w + (Pi.single a (1 : ZMod 2) : Fin n → ZMod 2) w = 0 := zmod2_add_self _
          linear_combination hcancel
      choose cv hcv using hpair
      refine ⟨∑ v : Fin n, g v • cv v, ?_⟩
      -- Note: bdMap1 E is ZMod 2-linear (for z : ZMod 2, z = 0 ∨ z = 1)
      have hsmul : ∀ (a : ZMod 2) (c : E → ZMod 2), bdMap1 E (a • c) = a • bdMap1 E c := fun a c => by
        have ha : a = 0 ∨ a = 1 := zmod2_cases a
        rcases ha with rfl | rfl
        · rw [zero_smul, zero_smul, map_zero]
        · rw [one_smul, one_smul]
      rw [map_sum]; simp_rw [hsmul, hcv]
      ext w; simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib]
      have h1 : (∑ v : Fin n, g v * (Pi.single v0 (1 : ZMod 2) : Fin n → ZMod 2) w) = (∑ v : Fin n, g v) * (Pi.single v0 (1 : ZMod 2) : Fin n → ZMod 2) w := by
        rw [← Finset.sum_mul]
      have h2 : (∑ v : Fin n, g v * (Pi.single v (1 : ZMod 2) : Fin n → ZMod 2) w) = g w := by
        rw [← Finset.sum_subset (Finset.subset_univ ({w} : Finset (Fin n))) (fun v _ hv => by
          have : v ≠ w := fun h => hv (Finset.mem_singleton.mpr h)
          simp [Pi.single_eq_of_ne (Ne.symm this)])]
        simp
      have hsum0 : ∑ v : Fin n, g v = 0 := hg
      rw [h1, hsum0, zero_mul, zero_add, h2]
  -- 3. Cardinality calculation: 2 ^ E.card = 2 ^ (n - 1) * |ker bdMap1| and |im bdMap2| = 2 ^ T.card
  have hsum_surj : Finset.univ.image (sumCoords (n := n)) = Finset.univ := by
    ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact ⟨Pi.single ⟨0, by omega⟩ z, by rw [sumCoords_apply]; simp⟩
  have hker_sum_card : (Finset.univ.filter (fun g : Fin n → ZMod 2 => sumCoords g = 0)).card * 2 = 2 ^ n := by
    have h := addHom_card_eq_image_mul_ker (sumCoords (n := n))
    rw [hsum_surj] at h
    have hcardA : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by simp
    have hcardB : (Finset.univ : Finset (ZMod 2)).card = 2 := by decide
    rw [hcardA, hcardB, mul_comm] at h; exact h.symm
  have him1_card : (Finset.univ.image (bdMap1 E)).card = 2 ^ (n - 1) := by
    rw [him1_eq]
    have hpow : 2 ^ n = 2 ^ (n - 1) * 2 := by
      have : n = (n - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
    exact Nat.mul_right_cancel (by norm_num : 0 < 2) (hker_sum_card.trans hpow)
  have hker1_card : (Finset.univ.filter (fun c : E → ZMod 2 => bdMap1 E c = 0)).card = 2 ^ T.card := by
    have h := addHom_card_eq_image_mul_ker (bdMap1 E)
    have hcardA : Fintype.card (E → ZMod 2) = 2 ^ E.card := by simp
    rw [hcardA, him1_card] at h
    have heul : n + T.card = E.card + 1 := D.euler
    have hpow : 2 ^ E.card = 2 ^ (n - 1) * 2 ^ T.card := by
      rw [← pow_add]; congr 1
      have : 1 ≤ n := by omega
      omega
    rw [hpow] at h
    exact (Nat.mul_left_cancel (by positivity : 0 < 2 ^ (n - 1)) h).symm
  have him2_card : (Finset.univ.image (bdMap2 T E)).card = 2 ^ T.card := by
    rw [Finset.card_image_of_injective _ hinj2, Finset.card_univ, Fintype.card_fun, Fintype.card_coe]
    simp
  have hsub : Finset.univ.image (bdMap2 T E) ⊆ Finset.univ.filter (fun c : E → ZMod 2 => bdMap1 E c = 0) := by
    intro c hc
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, bdMap1_comp_bdMap2 D T (Finset.Subset.refl _) E (Finset.Subset.refl _) f⟩
  have heq_sets : Finset.univ.image (bdMap2 T E) = Finset.univ.filter (fun c : E → ZMod 2 => bdMap1 E c = 0) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [him2_card, hker1_card])
  refine ⟨hinj2, fun c hc => ?_⟩
  have hmem : c ∈ Finset.univ.image (bdMap2 T E) := by
    rw [heq_sets]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
  obtain ⟨f, _, hf⟩ := Finset.mem_image.mp hmem
  exact ⟨f, hf⟩

/-- Extended dual adjacency on Option triangles avoiding contact edges G. -/
def dualAdjNotG {n : ℕ} (T : Finset (Fin n × Fin n × Fin n)) (EG : Finset (Fin n × Fin n)) :
    Option (Fin n × Fin n × Fin n) → Option (Fin n × Fin n × Fin n) → Prop
  | none, some t => t ∈ T ∧ ∃ d ∈ hullDirEdges T, d ∈ triDirEdges t ∧ mkEdge d.1 d.2 ∉ EG
  | some t, none => t ∈ T ∧ ∃ d ∈ hullDirEdges T, d ∈ triDirEdges t ∧ mkEdge d.1 d.2 ∉ EG
  | some t₁, some t₂ => t₁ ∈ T ∧ t₂ ∈ T ∧ ∃ d ∈ triDirEdges t₁, (d.2, d.1) ∈ triDirEdges t₂ ∧ mkEdge d.1 d.2 ∉ EG
  | none, none => False

/-- Interior triangles T_in obtained by removing the dual component of the outer face in dual(T) \ EG. -/
noncomputable def FoutTris {n : ℕ} (T : Finset (Fin n × Fin n × Fin n)) (EG : Finset (Fin n × Fin n)) :
    Finset (Fin n × Fin n × Fin n) :=
  by classical exact T.filter (fun t => Relation.ReflTransGen (dualAdjNotG T EG) none (some t))

noncomputable def TinTris {n : ℕ} (T : Finset (Fin n × Fin n × Fin n)) (EG : Finset (Fin n × Fin n)) :
    Finset (Fin n × Fin n × Fin n) :=
  T \ FoutTris T EG

lemma mem_FoutTris {n : ℕ} {T : Finset (Fin n × Fin n × Fin n)} {EG : Finset (Fin n × Fin n)}
    {t : Fin n × Fin n × Fin n} :
    t ∈ FoutTris T EG ↔ t ∈ T ∧ Relation.ReflTransGen (dualAdjNotG T EG) none (some t) := by
  classical simp [FoutTris]

lemma mem_TinTris {n : ℕ} {T : Finset (Fin n × Fin n × Fin n)} {EG : Finset (Fin n × Fin n)}
    {t : Fin n × Fin n × Fin n} :
    t ∈ TinTris T EG ↔ t ∈ T ∧ ¬ Relation.ReflTransGen (dualAdjNotG T EG) none (some t) := by
  simp only [TinTris, Finset.mem_sdiff, mem_FoutTris]; tauto

/-- Key lemma: if f : T → ZMod 2 has bdMap2 f = 0 on all edges outside EG, then f vanishes on FoutTris. -/
lemma f_zero_on_Fout {n : ℕ} {Q : Fin n → ℝ × ℝ} (D : ValidTri Q)
    (EG : Finset (Fin n × Fin n)) (f : D.tris → ZMod 2)
    (hf_out : ∀ e : edgesOf D.tris, e.1 ∉ EG → bdMap2 D.tris (edgesOf D.tris) f e = 0) :
    ∀ t : D.tris, t.1 ∈ FoutTris D.tris EG → f t = 0 := by
  let T := D.tris
  let E := edgesOf T
  have hedge_dir : ∀ t ∈ T, ∀ u v : Fin n, mkEdge u v ∈ triEdges t →
      (u, v) ∈ triDirEdges t ∨ (v, u) ∈ triDirEdges t := by
    intro t _ u v hmem
    dsimp [triEdges] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    dsimp [triDirEdges]; simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hmem with h | h | h <;> rw [mkEdge_eq_iff] at h <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; left; exact Prod.ext h1 h2
    · right; left; exact Prod.ext h2 h1
    · left; right; left; exact Prod.ext h1 h2
    · right; right; left; exact Prod.ext h2 h1
    · left; right; right; exact Prod.ext h1 h2
    · right; right; right; exact Prod.ext h2 h1
  have haux : ∀ x : Option (Fin n × Fin n × Fin n),
      Relation.ReflTransGen (dualAdjNotG T EG) none x →
      ∀ t (ht : t ∈ T), x = some t → f ⟨t, ht⟩ = 0 := by
    intro x hp
    induction hp with
    | refl => intro t _ h; cases h
    | @tail a b _ hstep ih =>
      intro t ht hb; subst hb
      cases a with
      | none =>
        obtain ⟨_, d, hd_hull, hd_t, hd_notG⟩ := hstep
        have hd_nopp : (d.2, d.1) ∉ dirEdgesOf T := (Finset.mem_filter.mp hd_hull).2
        have hde_t : mkEdge d.1 d.2 ∈ triEdges t := by
          dsimp [triDirEdges] at hd_t; simp only [Finset.mem_insert, Finset.mem_singleton] at hd_t
          dsimp [triEdges]; rcases hd_t with h | h | h <;> rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2] <;> simp
        have he_mem : mkEdge d.1 d.2 ∈ E := Finset.mem_biUnion.mpr ⟨t, ht, hde_t⟩
        have h0 := hf_out ⟨mkEdge d.1 d.2, he_mem⟩ hd_notG
        rw [bdMap2_apply] at h0
        rw [← Finset.sum_subset (Finset.subset_univ ({⟨t, ht⟩} : Finset T)) (fun s _ hs => by
          dsimp only; split_ifs with hmem_s
          · exfalso; apply hs; simp only [Finset.mem_singleton]
            rcases hedge_dir s.1 s.2 d.1 d.2 hmem_s with hdir | hdir
            · exact Subtype.ext (D.edge_unique d s.1 s.2 t ht hdir hd_t)
            · exact (hd_nopp (Finset.mem_biUnion.mpr ⟨s.1, s.2, hdir⟩)).elim
          · rfl)] at h0
        rw [Finset.sum_singleton] at h0; simpa [hde_t] using h0
      | some t₁ =>
        obtain ⟨ht₁, _, d, hd1, hd2, hd_notG⟩ := hstep
        have hf1 : f ⟨t₁, ht₁⟩ = 0 := ih t₁ ht₁ rfl
        have hde1 : mkEdge d.1 d.2 ∈ triEdges t₁ := by
          dsimp [triDirEdges] at hd1; simp only [Finset.mem_insert, Finset.mem_singleton] at hd1
          dsimp [triEdges]; rcases hd1 with h | h | h <;> rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2] <;> simp
        have hde2 : mkEdge d.1 d.2 ∈ triEdges t := by
          dsimp [triDirEdges] at hd2; simp only [Finset.mem_insert, Finset.mem_singleton] at hd2
          dsimp [triEdges]; rcases hd2 with h | h | h <;> rw [mkEdge_symm, (Prod.mk.inj h).1, (Prod.mk.inj h).2] <;> simp [mkEdge_symm]
        have he_mem : mkEdge d.1 d.2 ∈ E := Finset.mem_biUnion.mpr ⟨t₁, ht₁, hde1⟩
        have hne12 : (⟨t₁, ht₁⟩ : T) ≠ ⟨t, ht⟩ := by
          intro heq; have ht1eq : t₁ = t := congrArg Subtype.val heq; subst ht1eq
          have hcan := D.canon t₁ ht₁
          have hne12' := hcan.1.ne; have hne13' := hcan.2.1.ne
          have hne23' : t₁.2.1 ≠ t₁.2.2 := fun h => by rw [h, orient_self_right] at hcan; linarith [hcan.2.2]
          dsimp [triDirEdges] at hd1 hd2; simp only [Finset.mem_insert, Finset.mem_singleton] at hd1 hd2
          rcases hd1 with h1 | h1 | h1 <;> rcases hd2 with h2 | h2 | h2 <;>
            simp only [Prod.mk.injEq] at h1 h2 <;> simp_all
        have h0 := hf_out ⟨mkEdge d.1 d.2, he_mem⟩ hd_notG
        rw [bdMap2_apply] at h0
        rw [← Finset.sum_subset (Finset.subset_univ ({⟨t₁, ht₁⟩, ⟨t, ht⟩} : Finset T)) (fun s _ hs => by
          dsimp only; split_ifs with hmem_s
          · exfalso; apply hs; simp only [Finset.mem_insert, Finset.mem_singleton]
            rcases hedge_dir s.1 s.2 d.1 d.2 hmem_s with hdir | hdir
            · left; exact Subtype.ext (D.edge_unique d s.1 s.2 t₁ ht₁ hdir hd1)
            · right; exact Subtype.ext (D.edge_unique (d.2, d.1) s.1 s.2 t ht hdir hd2)
          · rfl)] at h0
        rw [Finset.sum_pair hne12] at h0
        simp only [hde1, hde2, ↓reduceIte, hf1, zero_add] at h0
        exact h0
  intro t ht
  exact haux (some t.1) (mem_FoutTris.mp ht).2 t.1 t.2 rfl

/-- Helper: build a ZMod 2 1-chain along any walk in a subset of edges E. -/
lemma walk_to_chain {n : ℕ} {E : Finset (Fin n × Fin n)} {P : Fin n × Fin n → Prop}
    {u v : Fin n} (hwalk : Relation.ReflTransGen (fun a b => a ≠ b ∧ mkEdge a b ∈ E ∧ P (mkEdge a b)) u v) :
    ∃ c : E → ZMod 2, bdMap1 E c = Pi.single u 1 + Pi.single v 1 ∧
      ∀ e : E, c e ≠ 0 → P e.1 := by
  induction hwalk with
  | refl => refine ⟨0, ?_, by simp⟩; ext w; simp [zmod2_add_self]
  | @tail a b _ hstep ih =>
    obtain ⟨c, hc, hP⟩ := ih
    let eb : E := ⟨mkEdge a b, hstep.2.1⟩
    let cb : E → ZMod 2 := fun e => if e = eb then 1 else 0
    have hcb : bdMap1 E cb = Pi.single a 1 + Pi.single b 1 := by
      ext w; rw [bdMap1_apply]
      rw [Finset.sum_eq_single eb (fun e _ he => by dsimp [cb]; simp [he]) (fun h => (h (Finset.mem_univ _)).elim)]
      dsimp [cb]
      have hw_iff : (w = (mkEdge a b).1 ∨ w = (mkEdge a b).2) ↔ (w = a ∨ w = b) := by
        dsimp [mkEdge]; split_ifs <;> tauto
      simp only [eb, hw_iff, ↓reduceIte]
      by_cases ha : w = a
      · subst ha; simp [hstep.1]
      · by_cases hb : w = b
        · subst hb; simp [ha]
        · simp [ha, hb]
    refine ⟨c + cb, ?_, ?_⟩
    · rw [map_add, hc, hcb]; ext w; simp only [Pi.add_apply]
      have hcancel : (Pi.single a (1 : ZMod 2) : Fin n → ZMod 2) w + (Pi.single a (1 : ZMod 2) : Fin n → ZMod 2) w = 0 := zmod2_add_self _
      linear_combination hcancel
    · intro e hne
      by_cases he : e = eb
      · subst he; exact hstep.2.2
      · have hcb0 : cb e = 0 := if_neg he
        have hc_ne : c e ≠ 0 := by intro h; apply hne; simp [h, hcb0]
        exact hP e hc_ne

set_option maxHeartbeats 1600000 in
/-- Complete combinatorial characterization of T_in for a 2-connected contact graph embedded in D. -/
lemma Tin_properties {n : ℕ} {d : ℝ} {p : Fin n → Vec3}
    (h2 : twoConn p d) (D : ValidTri (fun i => klein (p i)))
    (hG_sub : edgesG p d ⊆ edgesOf D.tris) :
    let T := D.tris
    let EG := edgesG p d
    let Tin := TinTris T EG
    let Ein := edgesOf Tin
    let Bdir := hullDirEdges Tin
    Tin ⊆ T ∧
    Tin.Nonempty ∧
    (∀ e ∈ Bdir, mkEdge e.1 e.2 ∈ EG) ∧
    EG ⊆ Ein ∧
    (∀ v : Fin n, (Bdir.filter (fun e => e.1 = v)).card ≤ 1) ∧
    (∀ v : Fin n, (Bdir.filter (fun e => e.2 = v)).card = (Bdir.filter (fun e => e.1 = v)).card) ∧
    n + Tin.card = Ein.card + 1 ∧
    3 * Tin.card + Bdir.card = 2 * Ein.card ∧
    Tin.card = 2 * n - 2 - Bdir.card ∧
    Ein.card = 3 * n - 3 - Bdir.card ∧
    EG.card ≤ 3 * n - 3 - Bdir.card ∧
    (Bdir.image Prod.fst).card = Bdir.card := by
  intro T EG Tin Ein Bdir
  have hn : 3 ≤ n := h2.1
  have hTin_sub : Tin ⊆ T := Finset.sdiff_subset
  let E := edgesOf T
  have hconn_E : ∀ u v : Fin n, Relation.ReflTransGen (fun a b => a ≠ b ∧ mkEdge a b ∈ E) u v := by
    intro u v
    by_cases huv : u = v
    · rw [huv]
    · obtain ⟨w, hwu, hwv⟩ : ∃ w : Fin n, w ≠ u ∧ w ≠ v := by
        have hcard : (Finset.univ.erase u |>.erase v).card ≥ 1 := by
          have h1 := Finset.card_erase_add_one (Finset.mem_univ u)
          have h2' : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨Ne.symm huv, Finset.mem_univ v⟩
          have h3 := Finset.card_erase_add_one h2'
          simp only [Finset.card_univ, Fintype.card_fin] at h1; omega
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hcard)
        obtain ⟨hwv', hw'⟩ := Finset.mem_erase.mp hw
        exact ⟨w, (Finset.mem_erase.mp hw').1, hwv'⟩
      exact (h2.2 w u v hwu.symm hwv.symm).lift id fun a b h => ⟨h.2.2.1, hG_sub (mkEdge_mem_edgesG.mpr h.2.2)⟩
  obtain ⟨hinj2, hexact⟩ := chain_exact_validTri hn D hconn_E
  -- Helper: edge -> directed edge
  have hedge_dir : ∀ t ∈ T, ∀ u v : Fin n, mkEdge u v ∈ triEdges t →
      (u, v) ∈ triDirEdges t ∨ (v, u) ∈ triDirEdges t := by
    intro t _ u v hmem
    dsimp [triEdges] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    dsimp [triDirEdges]; simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hmem with h | h | h <;> rw [mkEdge_eq_iff] at h <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; left; exact Prod.ext h1 h2
    · right; left; exact Prod.ext h2 h1
    · left; right; left; exact Prod.ext h1 h2
    · right; right; left; exact Prod.ext h2 h1
    · left; right; right; exact Prod.ext h1 h2
    · right; right; right; exact Prod.ext h2 h1
  -- Property 1: every boundary edge of Tin is in EG
  have hbd_in_G : ∀ e ∈ Bdir, mkEdge e.1 e.2 ∈ EG := by
    intro e he
    obtain ⟨he_dir, he_nopp⟩ := Finset.mem_filter.mp he
    obtain ⟨t, ht_in, het⟩ := Finset.mem_biUnion.mp he_dir
    obtain ⟨ht_T, ht_not_out⟩ := mem_TinTris.mp ht_in
    by_contra hnotG
    by_cases hopp : (e.2, e.1) ∈ dirEdgesOf T
    · obtain ⟨t₂, ht₂_T, ht₂_e⟩ := Finset.mem_biUnion.mp hopp
      have ht₂_out : t₂ ∈ FoutTris T EG := by
        by_contra hnot; exact he_nopp (Finset.mem_biUnion.mpr ⟨t₂, Finset.mem_sdiff.mpr ⟨ht₂_T, hnot⟩, ht₂_e⟩)
      have hreach := (mem_FoutTris.mp ht₂_out).2
      have hstep : dualAdjNotG T EG (some t₂) (some t) :=
        ⟨ht₂_T, ht_T, (e.2, e.1), ht₂_e, het, by rwa [mkEdge_symm]⟩
      exact ht_not_out (Relation.ReflTransGen.tail hreach hstep)
    · have hhull : e ∈ hullDirEdges T := Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨t, ht_T, het⟩, hopp⟩
      exact ht_not_out (Relation.ReflTransGen.single ⟨ht_T, e, hhull, het, hnotG⟩)
  -- Property 2: EG ⊆ Ein
  have hEG_sub_Ein : EG ⊆ Ein := by
    intro e he
    obtain ⟨hlt, hm⟩ := mem_edgesG.mp he
    have he_mk : mkEdge e.1 e.2 = e := by dsimp [mkEdge]; simp [hlt.le]
    -- Pick a third vertex w ≠ e.1, e.2
    obtain ⟨w, hw1, hw2⟩ : ∃ w : Fin n, w ≠ e.1 ∧ w ≠ e.2 := by
      have hcard : (Finset.univ.erase e.1 |>.erase e.2).card ≥ 1 := by
        have h1 := Finset.card_erase_add_one (Finset.mem_univ e.1)
        have h2' : e.2 ∈ Finset.univ.erase e.1 := Finset.mem_erase.mpr ⟨hlt.ne', Finset.mem_univ e.2⟩
        have h3 := Finset.card_erase_add_one h2'
        simp only [Finset.card_univ, Fintype.card_fin] at h1; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hcard)
      obtain ⟨hw2', hw'⟩ := Finset.mem_erase.mp hw
      exact ⟨w, (Finset.mem_erase.mp hw').1, hw2'⟩
    let Pe : Fin n × Fin n → Prop := fun x => x ∈ EG ∧ x ≠ e
    have hp1 : Relation.ReflTransGen (fun a b => a ≠ b ∧ mkEdge a b ∈ E ∧ Pe (mkEdge a b)) e.1 w := by
      refine (h2.2 e.2 e.1 w hlt.ne hw2).lift id fun a b h => ?_
      refine ⟨h.2.2.1, hG_sub (mkEdge_mem_edgesG.mpr h.2.2), mkEdge_mem_edgesG.mpr h.2.2, fun heq => ?_⟩
      have : e.2 = a ∨ e.2 = b := by
        rw [← he_mk, mkEdge_eq_iff] at heq; rcases heq with ⟨_, h2'⟩ | ⟨h1', _⟩; exact Or.inr h2'.symm; exact Or.inl h1'.symm
      rcases this with h' | h'; exact h.1 h'.symm; exact h.2.1 h'.symm
    have hp2 : Relation.ReflTransGen (fun a b => a ≠ b ∧ mkEdge a b ∈ E ∧ Pe (mkEdge a b)) w e.2 := by
      refine (h2.2 e.1 w e.2 hw1 hlt.ne').lift id fun a b h => ?_
      refine ⟨h.2.2.1, hG_sub (mkEdge_mem_edgesG.mpr h.2.2), mkEdge_mem_edgesG.mpr h.2.2, fun heq => ?_⟩
      have : e.1 = a ∨ e.1 = b := by
        rw [← he_mk, mkEdge_eq_iff] at heq; rcases heq with ⟨h1', _⟩ | ⟨_, h2'⟩; exact Or.inl h1'.symm; exact Or.inr h2'.symm
      rcases this with h' | h'; exact h.1 h'.symm; exact h.2.1 h'.symm
    obtain ⟨c0, hc0_bd, hc0_P⟩ := walk_to_chain (P := Pe) (hp1.trans hp2)
    let ee : E := ⟨e, hG_sub he⟩
    let ce : E → ZMod 2 := fun x => if x = ee then 1 else 0
    have hce_bd : bdMap1 E ce = Pi.single e.1 1 + Pi.single e.2 1 := by
      ext v; rw [bdMap1_apply]
      rw [Finset.sum_eq_single ee (fun x _ hx => by dsimp [ce]; simp [hx]) (fun h => (h (Finset.mem_univ _)).elim)]
      dsimp [ce]; simp only [ee, ↓reduceIte]
      by_cases h1 : v = e.1
      · subst h1; simp [hlt.ne]
      · by_cases h2' : v = e.2
        · subst h2'; simp [h1]
        · simp [h1, h2']
    let c : E → ZMod 2 := c0 + ce
    have hc_ker : bdMap1 E c = 0 := by
      dsimp [c]; rw [map_add, hc0_bd, hce_bd]; ext v; simp only [Pi.add_apply, Pi.zero_apply]
      linear_combination zmod2_add_self ((Pi.single e.1 (1 : ZMod 2) : Fin n → ZMod 2) v) + zmod2_add_self ((Pi.single e.2 (1 : ZMod 2) : Fin n → ZMod 2) v)
    obtain ⟨f, hf⟩ := hexact c hc_ker
    have hf_out : ∀ x : E, x.1 ∉ EG → bdMap2 T E f x = 0 := by
      intro x hx; rw [hf]; dsimp [c, ce]
      have hx_ne : x ≠ ee := fun h => hx (h ▸ he)
      have hc0x : c0 x = 0 := by by_contra hne; exact hx (hc0_P x hne).1
      simp [hc0x, hx_ne]
    have hf_zero_out := f_zero_on_Fout D EG f hf_out
    have hfe : bdMap2 T E f ee = 1 := by
      rw [hf]; dsimp [c, ce]
      have hc0e : c0 ee = 0 := by by_contra hne; exact (hc0_P ee hne).2 rfl
      simp [hc0e]
    have hex_t : ∃ t : T, e ∈ triEdges t.1 ∧ f t ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : bdMap2 T E f ee = 0 := by
        rw [bdMap2_apply]; refine Finset.sum_eq_zero fun t _ => ?_
        split_ifs with hm
        · exact hall t hm
        · rfl
      rw [hfe] at h0; exact one_ne_zero h0
    obtain ⟨t, het, hft⟩ := hex_t
    have ht_in : t.1 ∈ Tin := by
      refine Finset.mem_sdiff.mpr ⟨t.2, fun hout => hft (hf_zero_out t hout)⟩
    exact Finset.mem_biUnion.mpr ⟨t.1, ht_in, het⟩
  -- Tin.Nonempty (since G has at least one edge!)
  have hTin_ne : Tin.Nonempty := by
    let u0 : Fin n := ⟨0, by omega⟩
    let v0 : Fin n := ⟨1, by omega⟩
    let w0 : Fin n := ⟨2, by omega⟩
    have hp := h2.2 w0 u0 v0 (by simp [u0, w0, Fin.ext_iff]) (by simp [v0, w0, Fin.ext_iff])
    have hne01 : u0 ≠ v0 := by simp [u0, v0, Fin.ext_iff]
    obtain ⟨b, hstep, _⟩ := (Relation.ReflTransGen.cases_head hp).resolve_left hne01
    have heG : mkEdge u0 b ∈ EG := mkEdge_mem_edgesG.mpr hstep.2.2
    obtain ⟨t, ht, _⟩ := Finset.mem_biUnion.mp (hEG_sub_Ein heG)
    exact ⟨t, ht⟩
  -- Property 3: no pinch point at v: (Bdir.filter (·.1 = v)).card ≤ 1
  have hno_pinch : ∀ v : Fin n, (Bdir.filter (fun e => e.1 = v)).card ≤ 1 := by
    intro v; rw [Finset.card_le_one]
    intro e₁ he₁ e₂ he₂
    obtain ⟨he₁_B, he₁_v⟩ := Finset.mem_filter.mp he₁
    obtain ⟨he₂_B, he₂_v⟩ := Finset.mem_filter.mp he₂
    by_contra hne_e
    let w₁ := e₁.2; let w₂ := e₂.2
    have he₁_eq : e₁ = (v, w₁) := Prod.ext he₁_v rfl
    have he₂_eq : e₂ = (v, w₂) := Prod.ext he₂_v rfl
    have hw12 : w₁ ≠ w₂ := fun h => hne_e (by rw [he₁_eq, he₂_eq, h])
    have he1G : mkEdge v w₁ ∈ EG := by have := hbd_in_G e₁ he₁_B; rwa [he₁_eq] at this
    have he2G : mkEdge v w₂ ∈ EG := by have := hbd_in_G e₂ he₂_B; rwa [he₂_eq] at this
    have hvw1 : v ≠ w₁ := (mkEdge_mem_edgesG.mp he1G).1
    have hvw2 : v ≠ w₂ := (mkEdge_mem_edgesG.mp he2G).1
    -- Walk in G - {v} from w₁ to w₂ → ZMod 2 cycle c supported on EG, only using (v, w₁) and (v, w₂) at v!
    let Pv : Fin n × Fin n → Prop := fun x => x ∈ EG ∧ x.1 ≠ v ∧ x.2 ≠ v
    have hwalk_v : Relation.ReflTransGen (fun a b => a ≠ b ∧ mkEdge a b ∈ E ∧ Pv (mkEdge a b)) w₁ w₂ := by
      refine (h2.2 v w₁ w₂ hvw1.symm hvw2.symm).lift id fun a b h => ?_
      refine ⟨h.2.2.1, hG_sub (mkEdge_mem_edgesG.mpr h.2.2), mkEdge_mem_edgesG.mpr h.2.2, ?_⟩
      dsimp [mkEdge]; split_ifs; exact ⟨h.1, h.2.1⟩; exact ⟨h.2.1, h.1⟩
    obtain ⟨c0, hc0_bd, hc0_P⟩ := walk_to_chain (P := Pv) hwalk_v
    let ee1 : E := ⟨mkEdge v w₁, hG_sub he1G⟩
    let ee2 : E := ⟨mkEdge v w₂, hG_sub he2G⟩
    have hee12 : ee1 ≠ ee2 := fun h => by
      have hm := congrArg Subtype.val h; dsimp [ee1, ee2] at hm
      rw [mkEdge_eq_iff] at hm; rcases hm with ⟨_, h2'⟩ | ⟨h1', _⟩
      · exact hw12 h2'
      · exact hvw2 h1'
    let ce1 : E → ZMod 2 := fun x => if x = ee1 then 1 else 0
    let ce2 : E → ZMod 2 := fun x => if x = ee2 then 1 else 0
    have hce_bd : ∀ (u : Fin n) (hu : v ≠ u) (hmem : mkEdge v u ∈ E),
        bdMap1 E (fun x : E => if x = ⟨mkEdge v u, hmem⟩ then 1 else 0) = Pi.single v 1 + Pi.single u 1 := by
      intro u hu hmem; ext z; rw [bdMap1_apply]
      rw [Finset.sum_eq_single ⟨mkEdge v u, hmem⟩ (fun x _ hx => by simp [hx]) (fun h => (h (Finset.mem_univ _)).elim)]
      have hz_iff : (z = (mkEdge v u).1 ∨ z = (mkEdge v u).2) ↔ (z = v ∨ z = u) := by
        dsimp [mkEdge]; split_ifs <;> tauto
      simp only [hz_iff, ↓reduceIte, Pi.add_apply]
      by_cases h1 : z = v
      · subst h1; simp [hu]
      · by_cases h2' : z = u
        · subst h2'; simp [h1]
        · simp [h1, h2']
    let c : E → ZMod 2 := c0 + ce1 + ce2
    have hc_ker : bdMap1 E c = 0 := by
      dsimp [c]; rw [map_add, map_add, hc0_bd, hce_bd w₁ hvw1 (hG_sub he1G), hce_bd w₂ hvw2 (hG_sub he2G)]
      ext z; simp only [Pi.add_apply, Pi.zero_apply]
      linear_combination zmod2_add_self ((Pi.single w₁ (1 : ZMod 2) : Fin n → ZMod 2) z) +
        zmod2_add_self ((Pi.single w₂ (1 : ZMod 2) : Fin n → ZMod 2) z) +
        zmod2_add_self ((Pi.single v (1 : ZMod 2) : Fin n → ZMod 2) z)
    obtain ⟨f, hf⟩ := hexact c hc_ker
    have hc0_v : ∀ x : E, (x.1.1 = v ∨ x.1.2 = v) → c0 x = 0 := by
      intro x hxv; by_contra hne
      have hP := hc0_P x hne
      rcases hxv with h | h; exact hP.2.1 h; exact hP.2.2 h
    have hf_out : ∀ x : E, x.1 ∉ EG → bdMap2 T E f x = 0 := by
      intro x hx; rw [hf]; dsimp [c, ce1, ce2]
      have h1 : x ≠ ee1 := fun h => hx (h ▸ he1G)
      have h2' : x ≠ ee2 := fun h => hx (h ▸ he2G)
      have h0 : c0 x = 0 := by by_contra hne; exact hx (hc0_P x hne).1
      simp [h0, h1, h2']
    have hf_zero_out := f_zero_on_Fout D EG f hf_out
    -- Helper: evaluate bdMap2 T E f on any edge incident to v
    have hc_at_v : ∀ (r : Fin n) (hm : mkEdge v r ∈ E),
        c ⟨mkEdge v r, hm⟩ = (if r = w₁ then 1 else 0) + (if r = w₂ then 1 else 0) := by
      intro r hm; dsimp [c, ce1, ce2]
      have hxv : (mkEdge v r).1 = v ∨ (mkEdge v r).2 = v := by dsimp [mkEdge]; split_ifs <;> tauto
      rw [hc0_v _ hxv, zero_add]
      have heq1 : (⟨mkEdge v r, hm⟩ : E) = ee1 ↔ r = w₁ := by
        simp only [Subtype.ext_iff, ee1, mkEdge_eq_iff]
        constructor
        · rintro (⟨_, h⟩ | ⟨h, _⟩)
          · exact h
          · exact (hvw1 h).elim
        · intro h; rw [h]; simp
      have heq2 : (⟨mkEdge v r, hm⟩ : E) = ee2 ↔ r = w₂ := by
        simp only [Subtype.ext_iff, ee2, mkEdge_eq_iff]
        constructor
        · rintro (⟨_, h⟩ | ⟨h, _⟩)
          · exact h
          · exact (hvw2 h).elim
        · intro h; rw [h]; simp
      simp [heq1, heq2]
    -- Start at t₁ ∈ Tin containing (v, w₁), and look at the maximal fan of Tin triangles around v with f = 1!
    -- Even cleaner: define S_fan := {t ∈ Tin | f ⟨t, hTin_sub ht⟩ = 1 ∧ ∃ u, (v, u) ∈ triDirEdges t}!
    -- Count out-edges (v, u) vs in-edges (u, v) of S_fan at v!
    -- WAIT: for EVERY triangle t ∈ S_fan, t has ONE unique out-edge (v, u_out) and ONE unique in-edge (u_in, v)!
    -- Look at ANY r : Fin n: how does (v, r) ∈ dirEdgesOf S_fan compare to (r, v) ∈ dirEdgesOf S_fan?
    -- By bdMap2 f (mkEdge v r) = c (mkEdge v r):
    --   * If r ∉ {w₁, w₂}: c(mkEdge v r) = 0, so f takes the SAME value on both sides of mkEdge v r!
    --     (And on Fout / outer face, f = 0!)
    --     So (v, r) ∈ dirEdgesOf S_fan ↔ (r, v) ∈ dirEdgesOf S_fan!!
    --   * If r = w₁: (w₁, v) ∉ dirEdgesOf Tin (since (v, w₁) ∈ Bdir!), so (w₁, v) ∉ dirEdgesOf S_fan,
    --     while on (v, w₁) the other side has f = 0 and c(mkEdge v w₁) = 1, so the unique t₁ ∈ Tin with (v, w₁) ∈ triDirEdges t₁ has f t₁ = 1, hence (v, w₁) ∈ dirEdgesOf S_fan!!
    --   * If r = w₂: similarly (w₂, v) ∉ dirEdgesOf S_fan AND (v, w₂) ∈ dirEdgesOf S_fan!!
    -- THEREFORE: #{r | (v, r) ∈ dirEdgesOf S_fan} = #{r | (r, v) ∈ dirEdgesOf S_fan} + 2!!
    -- YET EVERY t ∈ S_fan contributes EXACTLY 1 to #{r | (v, r) ∈ dirEdgesOf S_fan} AND EXACTLY 1 to #{r | (r, v) ∈ dirEdgesOf S_fan}!!
    -- SO S_fan.card = S_fan.card + 2, CONTRADICTION!!
    let Sfan : Finset (Fin n × Fin n × Fin n) :=
      Tin.filter (fun t => ∃ ht : t ∈ T, f ⟨t, ht⟩ = 1 ∧ ∃ r, (v, r) ∈ triDirEdges t)
    have hfan_out_in : ∀ t ∈ Sfan,
        ((triDirEdges t).filter (fun e => e.1 = v)).card = 1 ∧
        ((triDirEdges t).filter (fun e => e.2 = v)).card = 1 := by
      intro t ht
      have ht_T : t ∈ T := hTin_sub (Finset.mem_filter.mp ht).1
      have hcan := D.canon t ht_T
      have hne12 := hcan.1.ne; have hne13 := hcan.2.1.ne
      have hne23 : t.2.1 ≠ t.2.2 := fun h => by rw [h, orient_self_right] at hcan; linarith [hcan.2.2]
      obtain ⟨_, _, r, hr⟩ := (Finset.mem_filter.mp ht).2
      dsimp [triDirEdges] at hr ⊢; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hr
      rcases hr with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · constructor
        · rw [Finset.card_eq_one]; refine ⟨(t.1, t.2.1), ?_⟩; ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; constructor <;> [rintro ⟨(⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩), h3⟩; rintro ⟨h1, h2⟩] <;> simp_all
        · rw [Finset.card_eq_one]; refine ⟨(t.2.2, t.1), ?_⟩; ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; constructor <;> [rintro ⟨(⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩), h3⟩; rintro ⟨h1, h2⟩] <;> simp_all
      · constructor
        · rw [Finset.card_eq_one]; refine ⟨(t.2.1, t.2.2), ?_⟩; ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; constructor <;> [rintro ⟨(⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩), h3⟩; rintro ⟨h1, h2⟩] <;> simp_all
        · rw [Finset.card_eq_one]; refine ⟨(t.1, t.2.1), ?_⟩; ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; constructor <;> [rintro ⟨(⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩), h3⟩; rintro ⟨h1, h2⟩] <;> simp_all
      · constructor
        · rw [Finset.card_eq_one]; refine ⟨(t.2.2, t.1), ?_⟩; ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; constructor <;> [rintro ⟨(⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩), h3⟩; rintro ⟨h1, h2⟩] <;> simp_all
        · rw [Finset.card_eq_one]; refine ⟨(t.2.1, t.2.2), ?_⟩; ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; constructor <;> [rintro ⟨(⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩), h3⟩; rintro ⟨h1, h2⟩] <;> simp_all
    -- Count out-rays and in-rays of Sfan at v
    let Rout : Finset (Fin n) := Finset.univ.filter (fun r => (v, r) ∈ dirEdgesOf Sfan)
    let Rin : Finset (Fin n) := Finset.univ.filter (fun r => (r, v) ∈ dirEdgesOf Sfan)
    have hRout_eq : Rout.card = Sfan.card := by
      -- Each t ∈ Sfan has a unique r with (v, r) ∈ triDirEdges t, and distinct t have distinct r (D.edge_unique)
      have hbiU : (dirEdgesOf Sfan).filter (fun e => e.1 = v) =
          Sfan.biUnion (fun t => (triDirEdges t).filter (fun e => e.1 = v)) := by
        ext e; simp [dirEdgesOf, Finset.mem_filter, Finset.mem_biUnion]; tauto
      have hdisj : Set.PairwiseDisjoint (Sfan : Set (Fin n × Fin n × Fin n))
          (fun t => (triDirEdges t).filter (fun e => e.1 = v)) := by
        intro t₁ ht₁ t₂ ht₂ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro e hm1 hm2
        exact hne (D.edge_unique e t₁ (hTin_sub (Finset.mem_filter.mp ht₁).1)
          t₂ (hTin_sub (Finset.mem_filter.mp ht₂).1) (Finset.mem_filter.mp hm1).1 (Finset.mem_filter.mp hm2).1)
      have hc1 : ((dirEdgesOf Sfan).filter (fun e => e.1 = v)).card = Sfan.card := by
        rw [hbiU, Finset.card_biUnion hdisj]
        calc ∑ t ∈ Sfan, ((triDirEdges t).filter (fun e => e.1 = v)).card
            = ∑ _t ∈ Sfan, 1 := Finset.sum_congr rfl fun t ht => (hfan_out_in t ht).1
          _ = Sfan.card := by simp
      rw [← hc1]
      refine Finset.card_bij (fun r _ => (v, r)) ?_ ?_ ?_
      · intro r hr; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).2, rfl⟩
      · intro r₁ _ r₂ _ h; exact (Prod.mk.inj h).2
      · intro e he; simp only [Finset.mem_filter] at he
        exact ⟨e.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Prod.ext he.2.symm rfl : (v, e.2) = e) ▸ he.1⟩, Prod.ext he.2.symm rfl⟩
    have hRin_eq : Rin.card = Sfan.card := by
      have hbiU : (dirEdgesOf Sfan).filter (fun e => e.2 = v) =
          Sfan.biUnion (fun t => (triDirEdges t).filter (fun e => e.2 = v)) := by
        ext e; simp [dirEdgesOf, Finset.mem_filter, Finset.mem_biUnion]; tauto
      have hdisj : Set.PairwiseDisjoint (Sfan : Set (Fin n × Fin n × Fin n))
          (fun t => (triDirEdges t).filter (fun e => e.2 = v)) := by
        intro t₁ ht₁ t₂ ht₂ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro e hm1 hm2
        exact hne (D.edge_unique e t₁ (hTin_sub (Finset.mem_filter.mp ht₁).1)
          t₂ (hTin_sub (Finset.mem_filter.mp ht₂).1) (Finset.mem_filter.mp hm1).1 (Finset.mem_filter.mp hm2).1)
      have hc1 : ((dirEdgesOf Sfan).filter (fun e => e.2 = v)).card = Sfan.card := by
        rw [hbiU, Finset.card_biUnion hdisj]
        calc ∑ t ∈ Sfan, ((triDirEdges t).filter (fun e => e.2 = v)).card
            = ∑ _t ∈ Sfan, 1 := Finset.sum_congr rfl fun t ht => (hfan_out_in t ht).2
          _ = Sfan.card := by simp
      rw [← hc1]
      refine Finset.card_bij (fun r _ => (r, v)) ?_ ?_ ?_
      · intro r hr; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).2, rfl⟩
      · intro r₁ _ r₂ _ h; exact (Prod.mk.inj h).1
      · intro e he; simp only [Finset.mem_filter] at he
        exact ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Prod.ext rfl he.2.symm : (e.1, v) = e) ▸ he.1⟩, Prod.ext rfl he.2.symm⟩
    -- Now compare Rout and Rin pointwise using bdMap2 f = c!
    -- For ANY r : Fin n, compute (if r ∈ Rout then 1 else 0) + (if r ∈ Rin then 1 else 0) in ZMod 2!
    -- Wait: (v, r) ∈ dirEdgesOf Sfan ↔ ∃ t ∈ T, (v, r) ∈ triDirEdges t ∧ f t = 1 (since f = 0 on Fout!).
    -- And (r, v) ∈ dirEdgesOf Sfan ↔ ∃ t ∈ T, (r, v) ∈ triDirEdges t ∧ f t = 1!
    -- Therefore, if mkEdge v r ∈ E, then (if r ∈ Rout then 1 else 0) + (if r ∈ Rin then 1 else 0) = bdMap2 T E f (mkEdge v r) = c (mkEdge v r)!
    have hZ2_parity : ∀ r : Fin n, (r ∈ Rout ↔ r ∈ Rin) ↔ (r ≠ w₁ ∧ r ≠ w₂) := by
      intro r
      have hvr_iff : r ∈ Rout ↔ ∃ t : T, (v, r) ∈ triDirEdges t.1 ∧ f t = 1 := by
        simp only [Rout, Finset.mem_filter, Finset.mem_univ, true_and, dirEdgesOf, Finset.mem_biUnion, Sfan]
        constructor
        · rintro ⟨t, ⟨ht_in, ht_T, hft, _⟩, hvr⟩; exact ⟨⟨t, ht_T⟩, hvr, hft⟩
        · rintro ⟨t, hvr, hft⟩
          have ht_in : t.1 ∈ Tin := Finset.mem_sdiff.mpr ⟨t.2, fun hout => by
            have := hf_zero_out t hout; rw [hft] at this; exact one_ne_zero this⟩
          exact ⟨t.1, ⟨ht_in, t.2, hft, r, hvr⟩, hvr⟩
      have hrv_iff : r ∈ Rin ↔ ∃ t : T, (r, v) ∈ triDirEdges t.1 ∧ f t = 1 := by
        simp only [Rin, Finset.mem_filter, Finset.mem_univ, true_and, dirEdgesOf, Finset.mem_biUnion, Sfan]
        constructor
        · rintro ⟨t, ⟨ht_in, ht_T, hft, _⟩, hrv⟩; exact ⟨⟨t, ht_T⟩, hrv, hft⟩
        · rintro ⟨t, hrv, hft⟩
          have ht_in : t.1 ∈ Tin := Finset.mem_sdiff.mpr ⟨t.2, fun hout => by
            have := hf_zero_out t hout; rw [hft] at this; exact one_ne_zero this⟩
          have hhas_out : ∃ r', (v, r') ∈ triDirEdges t.1 := by
            dsimp [triDirEdges] at hrv ⊢; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hrv
            rcases hrv with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact ⟨t.1.2.2, by simp⟩
            · exact ⟨t.1.1, by simp⟩
            · exact ⟨t.1.2.1, by simp⟩
          exact ⟨t.1, ⟨ht_in, t.2, hft, hhas_out⟩, hrv⟩
      by_cases hmE : mkEdge v r ∈ E
      · -- Compute bdMap2 T E f ⟨mkEdge v r, hmE⟩ = (if r ∈ Rout then 1 else 0) + (if r ∈ Rin then 1 else 0)
        have hbd_sum : bdMap2 T E f ⟨mkEdge v r, hmE⟩ =
            (if r ∈ Rout then (1 : ZMod 2) else 0) + (if r ∈ Rin then 1 else 0) := by
          have hne_vr : v ≠ r := by
            obtain ⟨t, ht, het⟩ := Finset.mem_biUnion.mp hmE
            have hlt := triEdges_endpoints_ne ht het
            intro heq; subst heq; simp [mkEdge] at hlt
          -- Partition {t : T | mkEdge v r ∈ triEdges t.1} into at most 1 triangle with (v,r) and at most 1 with (r,v)
          let S1 := Finset.univ.filter (fun t : T => (v, r) ∈ triDirEdges t.1)
          let S2 := Finset.univ.filter (fun t : T => (r, v) ∈ triDirEdges t.1)
          have hdisj12 : Disjoint S1 S2 := by
            rw [Finset.disjoint_left]; intro t h1 h2'
            have h1' := (Finset.mem_filter.mp h1).2; have h2'' := (Finset.mem_filter.mp h2').2
            have hcan := D.canon t.1 t.2
            have hne12' := hcan.1.ne; have hne13' := hcan.2.1.ne
            have hne23' : t.1.2.1 ≠ t.1.2.2 := fun h => by rw [h, orient_self_right] at hcan; linarith [hcan.2.2]
            dsimp [triDirEdges] at h1' h2''; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1' h2''
            rcases h1' with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h2'' with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> simp_all
          have hsub_u : ∀ t : T, mkEdge v r ∈ triEdges t.1 ↔ t ∈ S1 ∪ S2 := by
            intro t; simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · exact hedge_dir t.1 t.2 v r
            · rintro (h | h)
              · dsimp [triDirEdges] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
                dsimp [triEdges]; rcases h with h' | h' | h' <;>
                  rw [(Prod.mk.inj h').1, (Prod.mk.inj h').2] <;> simp
              · dsimp [triDirEdges] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
                dsimp [triEdges]; rcases h with h' | h' | h' <;>
                  rw [mkEdge_symm, (Prod.mk.inj h').1, (Prod.mk.inj h').2] <;> simp [mkEdge_symm]
          have hsum_eq : bdMap2 T E f ⟨mkEdge v r, hmE⟩ = (∑ t ∈ S1, f t) + (∑ t ∈ S2, f t) := by
            rw [bdMap2_apply]
            rw [← Finset.sum_subset (Finset.subset_univ (S1 ∪ S2)) (fun t _ ht => by
              dsimp only; split_ifs with hm; exact (ht ((hsub_u t).mp hm)).elim; rfl)]
            rw [Finset.sum_union hdisj12]
            congr 1
            · exact Finset.sum_congr rfl fun t ht => if_pos ((hsub_u t).mpr (Finset.mem_union_left _ ht))
            · exact Finset.sum_congr rfl fun t ht => if_pos ((hsub_u t).mpr (Finset.mem_union_right _ ht))
          have hS1_val : (∑ t ∈ S1, f t) = if r ∈ Rout then 1 else 0 := by
            have hle1 : S1.card ≤ 1 := by
              rw [Finset.card_le_one]; intro t₁ ht₁ t₂ ht₂
              exact Subtype.ext (D.edge_unique (v, r) t₁.1 t₁.2 t₂.1 t₂.2
                (Finset.mem_filter.mp ht₁).2 (Finset.mem_filter.mp ht₂).2)
            by_cases hne : S1.Nonempty
            · obtain ⟨t₁, ht₁⟩ := hne
              have hS1_eq : S1 = {t₁} := by
                ext t; simp only [Finset.mem_singleton]
                exact ⟨fun ht => (Finset.card_le_one.mp hle1) t ht t₁ ht₁, fun h => h ▸ ht₁⟩
              rw [hS1_eq, Finset.sum_singleton]
              have hvr1 : (v, r) ∈ triDirEdges t₁.1 := (Finset.mem_filter.mp ht₁).2
              have hr_iff : r ∈ Rout ↔ f t₁ = 1 := by
                rw [hvr_iff]; constructor
                · rintro ⟨t, ht_vr, hft⟩
                  have : t = t₁ := Subtype.ext (D.edge_unique (v, r) t.1 t.2 t₁.1 t₁.2 ht_vr hvr1)
                  rwa [← this]
                · intro h; exact ⟨t₁, hvr1, h⟩
              have hft_cases : f t₁ = 0 ∨ f t₁ = 1 := zmod2_cases (f t₁)
              rcases hft_cases with h0 | h1
              · rw [h0, if_neg (fun h => by rw [hr_iff.mp h] at h0; exact one_ne_zero h0)]
              · rw [h1, if_pos (hr_iff.mpr h1)]
            · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, if_neg]
              intro hr; obtain ⟨t, hvr, _⟩ := hvr_iff.mp hr
              exact hne ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvr⟩⟩
          have hS2_val : (∑ t ∈ S2, f t) = if r ∈ Rin then 1 else 0 := by
            have hle1 : S2.card ≤ 1 := by
              rw [Finset.card_le_one]; intro t₁ ht₁ t₂ ht₂
              exact Subtype.ext (D.edge_unique (r, v) t₁.1 t₁.2 t₂.1 t₂.2
                (Finset.mem_filter.mp ht₁).2 (Finset.mem_filter.mp ht₂).2)
            by_cases hne : S2.Nonempty
            · obtain ⟨t₁, ht₁⟩ := hne
              have hS2_eq : S2 = {t₁} := by
                ext t; simp only [Finset.mem_singleton]
                exact ⟨fun ht => (Finset.card_le_one.mp hle1) t ht t₁ ht₁, fun h => h ▸ ht₁⟩
              rw [hS2_eq, Finset.sum_singleton]
              have hrv1 : (r, v) ∈ triDirEdges t₁.1 := (Finset.mem_filter.mp ht₁).2
              have hr_iff : r ∈ Rin ↔ f t₁ = 1 := by
                rw [hrv_iff]; constructor
                · rintro ⟨t, ht_rv, hft⟩
                  have : t = t₁ := Subtype.ext (D.edge_unique (r, v) t.1 t.2 t₁.1 t₁.2 ht_rv hrv1)
                  rwa [← this]
                · intro h; exact ⟨t₁, hrv1, h⟩
              have hft_cases : f t₁ = 0 ∨ f t₁ = 1 := zmod2_cases (f t₁)
              rcases hft_cases with h0 | h1
              · rw [h0, if_neg (fun h => by rw [hr_iff.mp h] at h0; exact one_ne_zero h0)]
              · rw [h1, if_pos (hr_iff.mpr h1)]
            · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, if_neg]
              intro hr; obtain ⟨t, hrv, _⟩ := hrv_iff.mp hr
              exact hne ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrv⟩⟩
          rw [hsum_eq, hS1_val, hS2_val]
        rw [hf, hc_at_v r hmE] at hbd_sum
        by_cases h1 : r = w₁
        · subst h1; simp only [↓reduceIte, hw12, add_zero, ne_eq, not_true_eq_false, false_and, iff_false] at hbd_sum ⊢
          intro hiff; by_cases hr : w₁ ∈ Rout
          · have hrin := hiff.mp hr; rw [if_pos hr, if_pos hrin, zmod2_add_self] at hbd_sum; exact one_ne_zero hbd_sum
          · have hrin : w₁ ∉ Rin := fun h => hr (hiff.mpr h); rw [if_neg hr, if_neg hrin, add_zero] at hbd_sum; exact one_ne_zero hbd_sum
        · by_cases h2' : r = w₂
          · subst h2'; simp only [h1, ↓reduceIte, zero_add, ne_eq, not_true_eq_false, and_false, iff_false] at hbd_sum ⊢
            intro hiff; by_cases hr : w₂ ∈ Rout
            · have hrin := hiff.mp hr; rw [if_pos hr, if_pos hrin, zmod2_add_self] at hbd_sum; exact one_ne_zero hbd_sum
            · have hrin : w₂ ∉ Rin := fun h => hr (hiff.mpr h); rw [if_neg hr, if_neg hrin, add_zero] at hbd_sum; exact one_ne_zero hbd_sum
          · simp only [h1, h2', ↓reduceIte, add_zero, ne_eq, not_false_eq_true, and_self, iff_true] at hbd_sum ⊢
            by_cases hr1 : r ∈ Rout <;> by_cases hr2 : r ∈ Rin <;> simp [hr1, hr2] at hbd_sum ⊢
      · have h1 : r ≠ w₁ := fun h => hmE (h ▸ hG_sub he1G)
        have h2' : r ≠ w₂ := fun h => hmE (h ▸ hG_sub he2G)
        have hno1 : r ∉ Rout := by
          intro hr; obtain ⟨t, hvr, _⟩ := hvr_iff.mp hr
          apply hmE; refine Finset.mem_biUnion.mpr ⟨t.1, t.2, ?_⟩
          dsimp [triDirEdges] at hvr; simp only [Finset.mem_insert, Finset.mem_singleton] at hvr
          dsimp [triEdges]; rcases hvr with h | h | h <;> rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2] <;> simp
        have hno2 : r ∉ Rin := by
          intro hr; obtain ⟨t, hrv, _⟩ := hrv_iff.mp hr
          apply hmE; refine Finset.mem_biUnion.mpr ⟨t.1, t.2, ?_⟩
          dsimp [triDirEdges] at hrv; simp only [Finset.mem_insert, Finset.mem_singleton] at hrv
          dsimp [triEdges]; rcases hrv with h | h | h <;> rw [mkEdge_symm, (Prod.mk.inj h).1, (Prod.mk.inj h).2] <;> simp [mkEdge_symm]
        simp [h1, h2', hno1, hno2]
    -- Also w₁ ∉ Rin and w₂ ∉ Rin (since (v, w₁), (v, w₂) ∈ Bdir = hullDirEdges Tin, so (w₁, v), (w₂, v) ∉ dirEdgesOf Tin!)
    have hw1_nin : w₁ ∉ Rin := by
      intro h; simp only [Rin, Finset.mem_filter, Finset.mem_univ, true_and] at h
      obtain ⟨t, ht_fan, hrv⟩ := Finset.mem_biUnion.mp h
      have ht_in := (Finset.mem_filter.mp ht_fan).1
      exact (Finset.mem_filter.mp he₁_B).2 (he₁_eq ▸ Finset.mem_biUnion.mpr ⟨t, ht_in, hrv⟩)
    have hw2_nin : w₂ ∉ Rin := by
      intro h; simp only [Rin, Finset.mem_filter, Finset.mem_univ, true_and] at h
      obtain ⟨t, ht_fan, hrv⟩ := Finset.mem_biUnion.mp h
      have ht_in := (Finset.mem_filter.mp ht_fan).1
      exact (Finset.mem_filter.mp he₂_B).2 (he₂_eq ▸ Finset.mem_biUnion.mpr ⟨t, ht_in, hrv⟩)
    have hw1_out : w₁ ∈ Rout := by
      by_contra hnot
      have := (hZ2_parity w₁).mp (by simp [hnot, hw1_nin]); exact this.1 rfl
    have hw2_out : w₂ ∈ Rout := by
      by_contra hnot
      have := (hZ2_parity w₂).mp (by simp [hnot, hw2_nin]); exact this.2 rfl
    have hRout_eq_union : Rout = Rin ∪ {w₁, w₂} := by
      ext r; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      by_cases h1 : r = w₁
      · subst h1; simp [hw1_out]
      · by_cases h2' : r = w₂
        · subst h2'; simp [hw2_out]
        · simp only [h1, h2', or_false]; exact (hZ2_parity r).mpr ⟨h1, h2'⟩
    have hdisj_w : Disjoint Rin {w₁, w₂} := by
      rw [Finset.disjoint_right]; intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl; exact hw1_nin; exact hw2_nin
    have hcard_contra : Rout.card = Rin.card + 2 := by
      rw [hRout_eq_union, Finset.card_union_of_disjoint hdisj_w, Finset.card_pair hw12]
    omega
  -- Property 4: balance at every vertex v: (Bdir.filter (·.2 = v)).card = (Bdir.filter (·.1 = v)).card
  have hBdir_bal : ∀ v : Fin n,
      (Bdir.filter (fun e => e.2 = v)).card = (Bdir.filter (fun e => e.1 = v)).card := by
    intro v
    -- Every t ∈ Tin incident to v has 1 out-edge and 1 in-edge at v; interior pairs cancel!
    let Tout := (dirEdgesOf Tin).filter (fun e => e.1 = v)
    let Tin_e := (dirEdgesOf Tin).filter (fun e => e.2 = v)
    let Iout := Tout.filter (fun e => (e.2, e.1) ∈ dirEdgesOf Tin)
    let Iin := Tin_e.filter (fun e => (e.2, e.1) ∈ dirEdgesOf Tin)
    have hTout_eq : Tout.card = (Tin.filter (fun t => ∃ r, (v, r) ∈ triDirEdges t)).card := by
      let Sv := Tin.filter (fun t => ∃ r, (v, r) ∈ triDirEdges t)
      have hbiU : Tout = Sv.biUnion (fun t => (triDirEdges t).filter (fun e => e.1 = v)) := by
        ext e; simp only [Tout, dirEdgesOf, Sv, Finset.mem_filter, Finset.mem_biUnion]
        constructor
        · rintro ⟨⟨t, ht, het⟩, rfl⟩; exact ⟨t, ⟨ht, e.2, het⟩, het, rfl⟩
        · rintro ⟨t, ⟨ht, _⟩, het, h1⟩; exact ⟨⟨t, ht, het⟩, h1⟩
      have hdisj : Set.PairwiseDisjoint (Sv : Set (Fin n × Fin n × Fin n))
          (fun t => (triDirEdges t).filter (fun e => e.1 = v)) := by
        intro t₁ ht₁ t₂ ht₂ hne; rw [Function.onFun, Finset.disjoint_left]; intro e h1 h2'
        exact hne (D.edge_unique e t₁ (hTin_sub (Finset.mem_filter.mp ht₁).1)
          t₂ (hTin_sub (Finset.mem_filter.mp ht₂).1) (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2').1)
      rw [hbiU, Finset.card_biUnion hdisj]
      calc ∑ t ∈ Sv, ((triDirEdges t).filter (fun e => e.1 = v)).card
          = ∑ _t ∈ Sv, 1 := Finset.sum_congr rfl fun t ht => by
              have hcan := D.canon t (hTin_sub (Finset.mem_filter.mp ht).1)
              have hne12 := hcan.1.ne; have hne13 := hcan.2.1.ne
              have hne23 : t.2.1 ≠ t.2.2 := fun h => by rw [h, orient_self_right] at hcan; linarith [hcan.2.2]
              obtain ⟨r, hr⟩ := (Finset.mem_filter.mp ht).2
              dsimp [triDirEdges] at hr ⊢; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hr
              rcases hr with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rw [Finset.card_eq_one]
              · exact ⟨(t.1, t.2.1), by ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; constructor <;> [rintro ⟨(⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩), h3⟩; rintro ⟨h1, h2⟩] <;> simp_all⟩
              · exact ⟨(t.2.1, t.2.2), by ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; constructor <;> [rintro ⟨(⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩), h3⟩; rintro ⟨h1, h2⟩] <;> simp_all⟩
              · exact ⟨(t.2.2, t.1), by ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; constructor <;> [rintro ⟨(⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩), h3⟩; rintro ⟨h1, h2⟩] <;> simp_all⟩
        _ = Sv.card := by simp
    have hTin_e_eq : Tin_e.card = (Tin.filter (fun t => ∃ r, (v, r) ∈ triDirEdges t)).card := by
      let Sv := Tin.filter (fun t => ∃ r, (v, r) ∈ triDirEdges t)
      have hbiU : Tin_e = Sv.biUnion (fun t => (triDirEdges t).filter (fun e => e.2 = v)) := by
        ext e; simp only [Tin_e, dirEdgesOf, Sv, Finset.mem_filter, Finset.mem_biUnion]
        constructor
        · rintro ⟨⟨t, ht, het⟩, rfl⟩
          have hhas : ∃ r, (e.2, r) ∈ triDirEdges t := by
            dsimp [triDirEdges] at het ⊢; simp only [Finset.mem_insert, Finset.mem_singleton] at het
            rcases het with h | h | h <;> rw [h]
            · exact ⟨t.2.2, by simp⟩
            · exact ⟨t.1, by simp⟩
            · exact ⟨t.2.1, by simp⟩
          exact ⟨t, ⟨ht, hhas⟩, het, rfl⟩
        · rintro ⟨t, ⟨ht, _⟩, het, h2'⟩; exact ⟨⟨t, ht, het⟩, h2'⟩
      have hdisj : Set.PairwiseDisjoint (Sv : Set (Fin n × Fin n × Fin n))
          (fun t => (triDirEdges t).filter (fun e => e.2 = v)) := by
        intro t₁ ht₁ t₂ ht₂ hne; rw [Function.onFun, Finset.disjoint_left]; intro e h1 h2'
        exact hne (D.edge_unique e t₁ (hTin_sub (Finset.mem_filter.mp ht₁).1)
          t₂ (hTin_sub (Finset.mem_filter.mp ht₂).1) (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2').1)
      rw [hbiU, Finset.card_biUnion hdisj]
      calc ∑ t ∈ Sv, ((triDirEdges t).filter (fun e => e.2 = v)).card
          = ∑ _t ∈ Sv, 1 := Finset.sum_congr rfl fun t ht => by
              have hcan := D.canon t (hTin_sub (Finset.mem_filter.mp ht).1)
              have hne12 := hcan.1.ne; have hne13 := hcan.2.1.ne
              have hne23 : t.2.1 ≠ t.2.2 := fun h => by rw [h, orient_self_right] at hcan; linarith [hcan.2.2]
              obtain ⟨r, hr⟩ := (Finset.mem_filter.mp ht).2
              dsimp [triDirEdges] at hr ⊢; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hr
              rcases hr with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rw [Finset.card_eq_one]
              · exact ⟨(t.2.2, t.1), by ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; constructor <;> [rintro ⟨(⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩), h3⟩; rintro ⟨h1, h2⟩] <;> simp_all⟩
              · exact ⟨(t.1, t.2.1), by ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; constructor <;> [rintro ⟨(⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩), h3⟩; rintro ⟨h1, h2⟩] <;> simp_all⟩
              · exact ⟨(t.2.1, t.2.2), by ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; constructor <;> [rintro ⟨(⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩), h3⟩; rintro ⟨h1, h2⟩] <;> simp_all⟩
        _ = Sv.card := by simp
    have hI_eq : Iout.card = Iin.card := by
      refine Finset.card_bij (fun e _ => (e.2, e.1)) ?_ ?_ ?_
      · intro e he; simp only [Iout, Iin, Tout, Tin_e, Finset.mem_filter] at he ⊢
        exact ⟨⟨he.2, he.1.2⟩, he.1.1⟩
      · intro e₁ _ e₂ _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
      · intro e he; refine ⟨(e.2, e.1), ?_, rfl⟩
        simp only [Iout, Iin, Tout, Tin_e, Finset.mem_filter] at he ⊢
        exact ⟨⟨he.2, he.1.2⟩, he.1.1⟩
    have hsplit1 : Tout.card = Iout.card + (Bdir.filter (fun e => e.1 = v)).card := by
      have h1 := Finset.card_filter_add_card_filter_not (s := Tout) (p := fun e => (e.2, e.1) ∈ dirEdgesOf Tin)
      have heq : Tout.filter (fun e => ¬ (e.2, e.1) ∈ dirEdgesOf Tin) = Bdir.filter (fun e => e.1 = v) := by
        ext e; simp only [Tout, Bdir, hullDirEdges, Finset.mem_filter]; tauto
      rw [← heq]; exact h1.symm
    have hsplit2 : Tin_e.card = Iin.card + (Bdir.filter (fun e => e.2 = v)).card := by
      have h1 := Finset.card_filter_add_card_filter_not (s := Tin_e) (p := fun e => (e.2, e.1) ∈ dirEdgesOf Tin)
      have heq : Tin_e.filter (fun e => ¬ (e.2, e.1) ∈ dirEdgesOf Tin) = Bdir.filter (fun e => e.2 = v) := by
        ext e; simp only [Tin_e, Bdir, hullDirEdges, Finset.mem_filter]; tauto
      rw [← heq]; exact h1.symm
    omega
  -- Property 5: Euler's formula for Tin: n + Tin.card = Ein.card + 1
  have heuler_in : n + Tin.card = Ein.card + 1 := by
    have hEin_sub : Ein ⊆ E := Finset.biUnion_subset_biUnion_of_subset_left _ hTin_sub
    -- 1. bdMap2 Tin Ein is injective
    have hinj2_in : Function.Injective (bdMap2 Tin Ein) := by
      rw [injective_iff_map_eq_zero]
      intro f hf
      let fT : T → ZMod 2 := fun t => if h : t.1 ∈ Tin then f ⟨t.1, h⟩ else 0
      have hfT_eval : ∀ (e : Fin n × Fin n) (heT : e ∈ E),
          bdMap2 T E fT ⟨e, heT⟩ =
            ∑ t ∈ Tin, if e ∈ triEdges t then (if h : t ∈ Tin then f ⟨t, h⟩ else 0) else 0 := by
        intro e heT; rw [bdMap2_apply]
        have h1 : (∑ t : T, if e ∈ triEdges t.1 then fT t else 0) =
            ∑ t ∈ T, if e ∈ triEdges t then (if h : t ∈ Tin then f ⟨t, h⟩ else 0) else 0 := by
          exact Finset.sum_coe_sort T (fun t => if e ∈ triEdges t then (if h : t ∈ Tin then f ⟨t, h⟩ else 0) else 0)
        rw [h1]
        exact (Finset.sum_subset hTin_sub (fun t _ hnt => by simp [hnt])).symm
      have hfT_zero : bdMap2 T E fT = 0 := by
        ext e; simp only [Pi.zero_apply]
        rw [hfT_eval e.1 e.2]
        by_cases he : e.1 ∈ Ein
        · have h0 : bdMap2 Tin Ein f ⟨e.1, he⟩ = 0 := congrFun hf ⟨e.1, he⟩
          trans bdMap2 Tin Ein f ⟨e.1, he⟩
          · rw [bdMap2_apply]
            rw [← Finset.sum_coe_sort Tin (fun t => if e.1 ∈ triEdges t then (if h : t ∈ Tin then f ⟨t, h⟩ else 0) else 0)]
            refine Finset.sum_congr rfl fun t _ => by simp [t.2]
          · exact h0
        · refine Finset.sum_eq_zero fun t ht => ?_
          have hnot : e.1 ∉ triEdges t := fun hm => he (Finset.mem_biUnion.mpr ⟨t, ht, hm⟩)
          simp [hnot]
      have hfT_eq0 : fT = 0 := hinj2 (by rw [hfT_zero, map_zero])
      ext t; have := congrFun hfT_eq0 ⟨t.1, hTin_sub t.2⟩
      simpa [fT, t.2] using this
    -- 2. Image of bdMap1 Ein equals ker(sumCoords) (since EG ⊆ Ein and G is connected)
    have hEin_ne : ∀ e ∈ Ein, e.1 ≠ e.2 := fun e he => by
      obtain ⟨t, ht, het⟩ := Finset.mem_biUnion.mp he
      exact (triEdges_endpoints_ne (hTin_sub ht) het).ne
    have hconn_Ein : ∀ u v : Fin n, Relation.ReflTransGen (fun a b => a ≠ b ∧ mkEdge a b ∈ Ein) u v := by
      intro u v
      by_cases huv : u = v
      · rw [huv]
      · obtain ⟨w, hwu, hwv⟩ : ∃ w : Fin n, w ≠ u ∧ w ≠ v := by
          have hcard : (Finset.univ.erase u |>.erase v).card ≥ 1 := by
            have h1 := Finset.card_erase_add_one (Finset.mem_univ u)
            have h2' : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨Ne.symm huv, Finset.mem_univ v⟩
            have h3 := Finset.card_erase_add_one h2'
            simp only [Finset.card_univ, Fintype.card_fin] at h1; omega
          obtain ⟨w, hw⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hcard)
          obtain ⟨hwv', hw'⟩ := Finset.mem_erase.mp hw
          exact ⟨w, (Finset.mem_erase.mp hw').1, hwv'⟩
        exact (h2.2 w u v hwu.symm hwv.symm).lift id fun a b h => ⟨h.2.2.1, hEG_sub_Ein (mkEdge_mem_edgesG.mpr h.2.2)⟩
    have him1_in_eq : Finset.univ.image (bdMap1 Ein) =
        Finset.univ.filter (fun g : Fin n → ZMod 2 => sumCoords g = 0) := by
      ext g; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨c, rfl⟩; exact sumCoords_comp_bdMap1 hEin_ne c
      · intro hg
        let v0 : Fin n := ⟨0, by omega⟩
        have hpair : ∀ v : Fin n, ∃ c : Ein → ZMod 2, bdMap1 Ein c = Pi.single v0 1 + Pi.single v 1 := fun v => by
          have hwalk : Relation.ReflTransGen (fun a b => a ≠ b ∧ mkEdge a b ∈ Ein ∧ True) v0 v :=
            (hconn_Ein v0 v).lift id fun a b h => ⟨h.1, h.2, trivial⟩
          obtain ⟨c, hc, _⟩ := walk_to_chain (P := fun _ => True) hwalk
          exact ⟨c, hc⟩
        choose cv hcv using hpair
        refine ⟨∑ v : Fin n, g v • cv v, ?_⟩
        have hsmul : ∀ (a : ZMod 2) (c : Ein → ZMod 2), bdMap1 Ein (a • c) = a • bdMap1 Ein c := fun a c => by
          have ha : a = 0 ∨ a = 1 := zmod2_cases a
          rcases ha with rfl | rfl
          · rw [zero_smul, zero_smul, map_zero]
          · rw [one_smul, one_smul]
        rw [map_sum]; simp_rw [hsmul, hcv]
        ext w; simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add,
          Finset.sum_add_distrib]
        have h1 : (∑ v : Fin n, g v * (Pi.single v0 (1 : ZMod 2) : Fin n → ZMod 2) w) = (∑ v : Fin n, g v) * (Pi.single v0 (1 : ZMod 2) : Fin n → ZMod 2) w := by
          rw [← Finset.sum_mul]
        have h2' : (∑ v : Fin n, g v * (Pi.single v (1 : ZMod 2) : Fin n → ZMod 2) w) = g w := by
          rw [← Finset.sum_subset (Finset.subset_univ ({w} : Finset (Fin n))) (fun v _ hv => by
            have : v ≠ w := fun h => hv (Finset.mem_singleton.mpr h)
            simp [Pi.single_eq_of_ne (Ne.symm this)])]
          simp
        have hsum0 : ∑ v : Fin n, g v = 0 := hg
        rw [h1, hsum0, zero_mul, zero_add, h2']
    -- 3. ker(bdMap1 Ein) = im(bdMap2 Tin Ein)
    have hker1_eq_im2 : Finset.univ.filter (fun c : Ein → ZMod 2 => bdMap1 Ein c = 0) =
        Finset.univ.image (bdMap2 Tin Ein) := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hc
        let cT : E → ZMod 2 := fun e => if h : e.1 ∈ Ein then c ⟨e.1, h⟩ else 0
        have hcT_ker : bdMap1 E cT = 0 := by
          ext v; simp only [Pi.zero_apply]
          have h0 : bdMap1 Ein c v = 0 := congrFun hc v
          trans bdMap1 Ein c v
          · rw [bdMap1_apply, bdMap1_apply]
            have h1 : (∑ e : E, if v = e.1.1 ∨ v = e.1.2 then cT e else 0) =
                ∑ e ∈ E, if v = e.1 ∨ v = e.2 then (if h : e ∈ Ein then c ⟨e, h⟩ else 0) else 0 := by
              exact Finset.sum_coe_sort E (fun e => if v = e.1 ∨ v = e.2 then (if h : e ∈ Ein then c ⟨e, h⟩ else 0) else 0)
            rw [h1, ← Finset.sum_subset hEin_sub (fun e _ hne => by simp [hne]),
                ← Finset.sum_coe_sort Ein (fun e => if v = e.1 ∨ v = e.2 then (if h : e ∈ Ein then c ⟨e, h⟩ else 0) else 0)]
            refine Finset.sum_congr rfl fun e _ => by simp [e.2]
          · exact h0
        obtain ⟨f, hf⟩ := hexact cT hcT_ker
        -- Show f = 0 on Fout! Wait: if e ∉ Ein, cT e = 0. Is every edge of dualAdjNotG outside Ein?
        -- WAIT: an edge of dualAdjNotG might have e ∉ EG, and BOTH incident triangles are in Fout (not Tin) so e ∉ Ein!
        -- Wait: could an edge e ∉ EG have one triangle in Fout and one in Tin? NO! Because then dualAdjNotG puts the Tin triangle in Fout too!
        -- So for EVERY e ∈ E with e ∉ EG, if ANY triangle containing e is in Fout or e is a hull edge of T, then e ∉ Ein!
        -- Even simpler: prove directly by induction on ReflTransGen dualAdjNotG none x that f vanishes on Fout!
        have hf_zero_out : ∀ t : T, t.1 ∈ FoutTris T EG → f t = 0 := by
          have haux : ∀ x : Option (Fin n × Fin n × Fin n),
              Relation.ReflTransGen (dualAdjNotG T EG) none x →
              ∀ t (ht : t ∈ T), x = some t → f ⟨t, ht⟩ = 0 := by
            intro x hp
            induction hp with
            | refl => intro t _ h; cases h
            | @tail a b hpre hstep ih =>
              intro t ht hb; subst hb
              have ht_out : t ∈ FoutTris T EG := mem_FoutTris.mpr ⟨ht, Relation.ReflTransGen.tail hpre hstep⟩
              cases a with
              | none =>
                obtain ⟨_, d, hd_hull, hd_t, _⟩ := hstep
                have hd_nopp : (d.2, d.1) ∉ dirEdgesOf T := (Finset.mem_filter.mp hd_hull).2
                have hde_t : mkEdge d.1 d.2 ∈ triEdges t := by
                  dsimp [triDirEdges] at hd_t; simp only [Finset.mem_insert, Finset.mem_singleton] at hd_t
                  dsimp [triEdges]; rcases hd_t with h | h | h <;> rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2] <;> simp
                have he_mem : mkEdge d.1 d.2 ∈ E := Finset.mem_biUnion.mpr ⟨t, ht, hde_t⟩
                have he_nin : mkEdge d.1 d.2 ∉ Ein := by
                  intro hm; obtain ⟨s, hs_in, hse⟩ := Finset.mem_biUnion.mp hm
                  rcases hedge_dir s (hTin_sub hs_in) d.1 d.2 hse with hdir | hdir
                  · have hst := D.edge_unique d s (hTin_sub hs_in) t ht hdir hd_t
                    exact (Finset.mem_sdiff.mp hs_in).2 (hst ▸ ht_out)
                  · exact hd_nopp (Finset.mem_biUnion.mpr ⟨s, hTin_sub hs_in, hdir⟩)
                have h0 : bdMap2 T E f ⟨mkEdge d.1 d.2, he_mem⟩ = 0 := by rw [hf]; dsimp [cT]; simp [he_nin]
                rw [bdMap2_apply] at h0
                rw [← Finset.sum_subset (Finset.subset_univ ({⟨t, ht⟩} : Finset T)) (fun s _ hs => by
                  dsimp only; split_ifs with hm
                  · exfalso; apply hs; simp only [Finset.mem_singleton]
                    rcases hedge_dir s.1 s.2 d.1 d.2 hm with hdir | hdir
                    · exact Subtype.ext (D.edge_unique d s.1 s.2 t ht hdir hd_t)
                    · exact (hd_nopp (Finset.mem_biUnion.mpr ⟨s.1, s.2, hdir⟩)).elim
                  · rfl)] at h0
                rw [Finset.sum_singleton] at h0; simpa [hde_t] using h0
              | some t₁ =>
                obtain ⟨ht₁, _, d, hd1, hd2, _⟩ := hstep
                have ht₁_out : t₁ ∈ FoutTris T EG := mem_FoutTris.mpr ⟨ht₁, hpre⟩
                have hf1 : f ⟨t₁, ht₁⟩ = 0 := ih t₁ ht₁ rfl
                have hde1 : mkEdge d.1 d.2 ∈ triEdges t₁ := by
                  dsimp [triDirEdges] at hd1; simp only [Finset.mem_insert, Finset.mem_singleton] at hd1
                  dsimp [triEdges]; rcases hd1 with h | h | h <;> rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2] <;> simp
                have hde2 : mkEdge d.1 d.2 ∈ triEdges t := by
                  dsimp [triDirEdges] at hd2; simp only [Finset.mem_insert, Finset.mem_singleton] at hd2
                  dsimp [triEdges]; rcases hd2 with h | h | h <;> rw [mkEdge_symm, (Prod.mk.inj h).1, (Prod.mk.inj h).2] <;> simp [mkEdge_symm]
                have he_mem : mkEdge d.1 d.2 ∈ E := Finset.mem_biUnion.mpr ⟨t₁, ht₁, hde1⟩
                have he_nin : mkEdge d.1 d.2 ∉ Ein := by
                  intro hm; obtain ⟨s, hs_in, hse⟩ := Finset.mem_biUnion.mp hm
                  rcases hedge_dir s (hTin_sub hs_in) d.1 d.2 hse with hdir | hdir
                  · have hst := D.edge_unique d s (hTin_sub hs_in) t₁ ht₁ hdir hd1
                    exact (Finset.mem_sdiff.mp hs_in).2 (hst ▸ ht₁_out)
                  · have hst := D.edge_unique (d.2, d.1) s (hTin_sub hs_in) t ht hdir hd2
                    exact (Finset.mem_sdiff.mp hs_in).2 (hst ▸ ht_out)
                have hne12 : (⟨t₁, ht₁⟩ : T) ≠ ⟨t, ht⟩ := by
                  intro heq; have ht1eq : t₁ = t := congrArg Subtype.val heq; subst ht1eq
                  have hcan := D.canon t₁ ht₁
                  have hne12' := hcan.1.ne; have hne13' := hcan.2.1.ne
                  have hne23' : t₁.2.1 ≠ t₁.2.2 := fun h => by rw [h, orient_self_right] at hcan; linarith [hcan.2.2]
                  dsimp [triDirEdges] at hd1 hd2; simp only [Finset.mem_insert, Finset.mem_singleton] at hd1 hd2
                  rcases hd1 with h1 | h1 | h1 <;> rcases hd2 with h2 | h2 | h2 <;>
                    simp only [Prod.mk.injEq] at h1 h2 <;> simp_all
                have h0 : bdMap2 T E f ⟨mkEdge d.1 d.2, he_mem⟩ = 0 := by rw [hf]; dsimp [cT]; simp [he_nin]
                rw [bdMap2_apply] at h0
                rw [← Finset.sum_subset (Finset.subset_univ ({⟨t₁, ht₁⟩, ⟨t, ht⟩} : Finset T)) (fun s _ hs => by
                  dsimp only; split_ifs with hm
                  · exfalso; apply hs; simp only [Finset.mem_insert, Finset.mem_singleton]
                    rcases hedge_dir s.1 s.2 d.1 d.2 hm with hdir | hdir
                    · left; exact Subtype.ext (D.edge_unique d s.1 s.2 t₁ ht₁ hdir hd1)
                    · right; exact Subtype.ext (D.edge_unique (d.2, d.1) s.1 s.2 t ht hdir hd2)
                  · rfl)] at h0
                rw [Finset.sum_pair hne12] at h0
                simp only [hde1, hde2, ↓reduceIte, hf1, zero_add] at h0
                exact h0
          intro t ht; exact haux (some t.1) (mem_FoutTris.mp ht).2 t.1 t.2 rfl
        refine ⟨fun t => f ⟨t.1, hTin_sub t.2⟩, ?_⟩
        ext e
        have heq := congrFun hf ⟨e.1, hEin_sub e.2⟩
        simp only [cT, e.2, ↓reduceDIte] at heq
        rw [← heq, bdMap2_apply, bdMap2_apply]
        have h1 : (∑ t : T, if e.1 ∈ triEdges t.1 then f t else 0) =
            ∑ t ∈ T, if e.1 ∈ triEdges t then (if h : t ∈ T then f ⟨t, h⟩ else 0) else 0 := by
          rw [← Finset.sum_coe_sort T (fun t => if e.1 ∈ triEdges t then (if h : t ∈ T then f ⟨t, h⟩ else 0) else 0)]
          exact Finset.sum_congr rfl fun t _ => by simp [t.2]
        rw [h1, ← Finset.sum_subset hTin_sub (fun t htT ht_nin => by
          have ht_out : t ∈ FoutTris T EG := by
            by_contra hnot; exact ht_nin (Finset.mem_sdiff.mpr ⟨htT, hnot⟩)
          simp [htT, hf_zero_out ⟨t, htT⟩ ht_out])]
        rw [← Finset.sum_coe_sort Tin (fun t => if e.1 ∈ triEdges t then (if h : t ∈ T then f ⟨t, h⟩ else 0) else 0)]
        exact Finset.sum_congr rfl fun t _ => by simp [hTin_sub t.2]
      · rintro ⟨f, rfl⟩
        exact bdMap1_comp_bdMap2 D Tin hTin_sub Ein (Finset.Subset.refl _) f
    -- 4. Count powers of 2 to get n + Tin.card = Ein.card + 1!
    have hsum_surj : Finset.univ.image (sumCoords (n := n)) = Finset.univ := by
      ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact ⟨Pi.single ⟨0, by omega⟩ z, by rw [sumCoords_apply]; simp⟩
    have hker_sum_card : (Finset.univ.filter (fun g : Fin n → ZMod 2 => sumCoords g = 0)).card * 2 = 2 ^ n := by
      have h := addHom_card_eq_image_mul_ker (sumCoords (n := n))
      rw [hsum_surj] at h
      have hcardA : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by simp
      have hcardB : (Finset.univ : Finset (ZMod 2)).card = 2 := by decide
      rw [hcardA, hcardB, mul_comm] at h; exact h.symm
    have him1_card : (Finset.univ.image (bdMap1 Ein)).card = 2 ^ (n - 1) := by
      rw [him1_in_eq]
      have hpow : 2 ^ n = 2 ^ (n - 1) * 2 := by
        have : n = (n - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ]
      exact Nat.mul_right_cancel (by norm_num : 0 < 2) (hker_sum_card.trans hpow)
    have hker1_card : (Finset.univ.filter (fun c : Ein → ZMod 2 => bdMap1 Ein c = 0)).card = 2 ^ Tin.card := by
      rw [hker1_eq_im2, Finset.card_image_of_injective _ hinj2_in, Finset.card_univ, Fintype.card_fun, Fintype.card_coe]
      simp
    have hpow_eq : 2 ^ Ein.card = 2 ^ (n - 1 + Tin.card) := by
      have h := addHom_card_eq_image_mul_ker (bdMap1 Ein)
      have hcardA : Fintype.card (Ein → ZMod 2) = 2 ^ Ein.card := by simp
      rw [hcardA, him1_card, hker1_card, ← pow_add] at h
      exact h
    have hexp := Nat.pow_right_injective (by norm_num : 2 ≤ 2) hpow_eq
    omega
  -- Property 6: Double counting 3 * Tin.card + Bdir.card = 2 * Ein.card
  have hdouble : 3 * Tin.card + Bdir.card = 2 * Ein.card := by
    -- |dirEdgesOf Tin| = 3 * Tin.card
    have hdir_card : (dirEdgesOf Tin).card = 3 * Tin.card := by
      have hdisj : Set.PairwiseDisjoint (Tin : Set (Fin n × Fin n × Fin n)) triDirEdges := by
        intro t₁ ht₁ t₂ ht₂ hne; rw [Function.onFun, Finset.disjoint_left]; intro d h1 h2'
        exact hne (D.edge_unique d t₁ (hTin_sub ht₁) t₂ (hTin_sub ht₂) h1 h2')
      rw [dirEdgesOf, Finset.card_biUnion hdisj]
      calc ∑ t ∈ Tin, (triDirEdges t).card
          = ∑ _t ∈ Tin, 3 := Finset.sum_congr rfl fun t ht => by
              have hcan := D.canon t (hTin_sub ht)
              have h12 := hcan.1.ne; have h13 := hcan.2.1.ne
              have h23 : t.2.1 ≠ t.2.2 := fun h => by rw [h, orient_self_right] at hcan; linarith [hcan.2.2]
              dsimp [triDirEdges]
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
              · simp only [Finset.mem_singleton, Prod.mk.injEq]; rintro ⟨h, _⟩; exact h23 h
              · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
                rintro (⟨h, _⟩ | ⟨h, _⟩); exact h12 h; exact h13 h
        _ = 3 * Tin.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    -- Partition dirEdgesOf Tin into Bdir (no opposite in dirEdgesOf Tin) and Idir (opposite in dirEdgesOf Tin)
    let Idir := (dirEdgesOf Tin).filter (fun d => (d.2, d.1) ∈ dirEdgesOf Tin)
    have hsplit_dir : (dirEdgesOf Tin).card = Idir.card + Bdir.card := by
      have h := Finset.card_filter_add_card_filter_not (s := dirEdgesOf Tin) (p := fun d => (d.2, d.1) ∈ dirEdgesOf Tin)
      exact h.symm
    -- Map d ↦ mkEdge d.1 d.2 sends Bdir bijectively onto Bundir := Bdir.image (fun d => mkEdge d.1 d.2),
    -- and sends Idir 2-to-1 onto Ein \ Bundir!
    let Bundir := Bdir.image (fun d => mkEdge d.1 d.2)
    have hB_inj : Set.InjOn (fun d : Fin n × Fin n => mkEdge d.1 d.2) Bdir := by
      intro d₁ hd₁ d₂ hd₂ h
      rw [mkEdge_eq_iff] at h
      rcases h with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
      · exact Prod.ext h1 h2'
      · exfalso
        have h1' : (d₁.2, d₁.1) = d₂ := Prod.ext h2' h1
        exact (Finset.mem_filter.mp hd₁).2 (h1' ▸ (Finset.mem_filter.mp hd₂).1)
    have hBundir_card : Bundir.card = Bdir.card := Finset.card_image_of_injOn hB_inj
    have hBundir_sub : Bundir ⊆ Ein := by
      intro e he; obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨t, ht, hdt⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hd).1
      refine Finset.mem_biUnion.mpr ⟨t, ht, ?_⟩
      dsimp [triDirEdges] at hdt; simp only [Finset.mem_insert, Finset.mem_singleton] at hdt
      dsimp [triEdges]; rcases hdt with h | h | h <;> rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2] <;> simp
    let Iundir := Ein \ Bundir
    have hIdir_card : Idir.card = 2 * Iundir.card := by
      -- Partition Idir into Idir_lt (d.1 < d.2) and Idir_gt (d.2 < d.1); each is in bijection with Iundir!
      let Ilt := Idir.filter (fun d => d.1 < d.2)
      let Igt := Idir.filter (fun d => d.2 < d.1)
      have hne_Idir : ∀ d ∈ Idir, d.1 ≠ d.2 := fun d hd => by
        obtain ⟨t, ht, hdt⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hd).1
        have hcan := D.canon t (hTin_sub ht)
        have h23 : t.2.1 ≠ t.2.2 := fun h => by rw [h, orient_self_right] at hcan; linarith [hcan.2.2]
        dsimp [triDirEdges] at hdt; simp only [Finset.mem_insert, Finset.mem_singleton] at hdt
        rcases hdt with rfl | rfl | rfl
        · exact hcan.1.ne
        · exact h23
        · exact hcan.2.1.ne'
      have hIdir_split : Idir.card = Ilt.card + Igt.card := by
        have h := Finset.card_filter_add_card_filter_not (s := Idir) (p := fun d => d.1 < d.2)
        have heq : Idir.filter (fun d => ¬ d.1 < d.2) = Igt := by
          ext d; simp only [Igt, Finset.mem_filter]
          constructor
          · rintro ⟨hd, hnot⟩; exact ⟨hd, lt_of_le_of_ne (not_lt.mp hnot) (hne_Idir d hd).symm⟩
          · rintro ⟨hd, hlt⟩; exact ⟨hd, not_lt.mpr hlt.le⟩
        rw [← heq]; exact h.symm
      have hIlt_eq_Igt : Ilt.card = Igt.card := by
        refine Finset.card_bij (fun d _ => (d.2, d.1)) ?_ ?_ ?_
        · intro d hd; simp only [Ilt, Igt, Idir, Finset.mem_filter] at hd ⊢; exact ⟨⟨hd.1.2, hd.1.1⟩, hd.2⟩
        · intro d₁ _ d₂ _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
        · intro d hd; refine ⟨(d.2, d.1), ?_, rfl⟩
          simp only [Ilt, Igt, Idir, Finset.mem_filter] at hd ⊢; exact ⟨⟨hd.1.2, hd.1.1⟩, hd.2⟩
      have hIlt_eq_Iundir : Ilt.card = Iundir.card := by
        refine Finset.card_bij (fun d _ => d) ?_ (fun _ _ _ _ h => h) ?_
        · intro d hd
          simp only [Ilt, Idir, Finset.mem_filter] at hd
          have hmk : mkEdge d.1 d.2 = d := by dsimp [mkEdge]; simp [hd.2.le]
          refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
          · obtain ⟨t, ht, hdt⟩ := Finset.mem_biUnion.mp hd.1.1
            refine Finset.mem_biUnion.mpr ⟨t, ht, ?_⟩
            rw [← hmk]; dsimp [triDirEdges] at hdt; simp only [Finset.mem_insert, Finset.mem_singleton] at hdt
            dsimp [triEdges]; rcases hdt with h | h | h <;> rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2] <;> simp
          · intro hB; obtain ⟨b, hb, hbeq⟩ := Finset.mem_image.mp hB
            rw [← hmk, mkEdge_eq_iff] at hbeq
            rcases hbeq with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
            · have : b = d := Prod.ext h1 h2'
              exact (Finset.mem_filter.mp hb).2 (this ▸ hd.1.2)
            · have : (b.2, b.1) = d := Prod.ext h2' h1
              exact (Finset.mem_filter.mp hb).2 (this ▸ hd.1.1)
        · intro e he
          obtain ⟨he_in, he_nB⟩ := Finset.mem_sdiff.mp he
          obtain ⟨t, ht, het⟩ := Finset.mem_biUnion.mp he_in
          have hlt := triEdges_endpoints_ne (hTin_sub ht) het
          have hmk : mkEdge e.1 e.2 = e := by dsimp [mkEdge]; simp [hlt.le]
          rcases hedge_dir t (hTin_sub ht) e.1 e.2 (hmk.symm ▸ het) with hdir | hdir
          · have he_d : e ∈ dirEdgesOf Tin := Finset.mem_biUnion.mpr ⟨t, ht, hdir⟩
            have hopp : (e.2, e.1) ∈ dirEdgesOf Tin := by
              by_contra hnot
              exact he_nB (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he_d, hnot⟩, hmk⟩)
            exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨he_d, hopp⟩, hlt⟩, rfl⟩
          · have hopp_d : (e.2, e.1) ∈ dirEdgesOf Tin := Finset.mem_biUnion.mpr ⟨t, ht, hdir⟩
            have he_d : e ∈ dirEdgesOf Tin := by
              by_contra hnot
              exact he_nB (Finset.mem_image.mpr ⟨(e.2, e.1), Finset.mem_filter.mpr ⟨hopp_d, hnot⟩, by rw [mkEdge_symm, hmk]⟩)
            exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨he_d, hopp_d⟩, hlt⟩, rfl⟩
      omega
    have hEin_split : Iundir.card + Bundir.card = Ein.card := Finset.card_sdiff_add_card_eq_card hBundir_sub
    omega
  -- Property 7: (Bdir.image Prod.fst).card = Bdir.card
  have hVbd_card : (Bdir.image Prod.fst).card = Bdir.card := by
    refine Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq => ?_
    have hle1 := hno_pinch e₁.1; rw [Finset.card_le_one] at hle1
    exact hle1 e₁ (Finset.mem_filter.mpr ⟨he₁, rfl⟩) e₂ (Finset.mem_filter.mpr ⟨he₂, heq.symm⟩)
  have hEG_card : EG.card ≤ Ein.card := Finset.card_le_card hEG_sub_Ein
  exact ⟨hTin_sub, hTin_ne, hbd_in_G, hEG_sub_Ein, hno_pinch, hBdir_bal, heuler_in, hdouble,
    by omega, by omega, by omega, hVbd_card⟩

/-! ### Part 6C: Every interior Delaunay triangle has a finite hyperbolic circumcenter -/

/-- Concavity of sqrt(1 - u² - v²) on the open unit disk via 3D Cauchy-Schwarz. -/
lemma sqrt_one_sub_sq_concave {p q : ℝ × ℝ} {s : ℝ}
    (hp : p.1 ^ 2 + p.2 ^ 2 < 1) (hq : q.1 ^ 2 + q.2 ^ 2 < 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    let x := ((1 - s) * p.1 + s * q.1, (1 - s) * p.2 + s * q.2)
    x.1 ^ 2 + x.2 ^ 2 < 1 ∧
    (1 - s) * sqrt (1 - p.1 ^ 2 - p.2 ^ 2) + s * sqrt (1 - q.1 ^ 2 - q.2 ^ 2) ≤
      sqrt (1 - x.1 ^ 2 - x.2 ^ 2) := by
  intro x
  have h1p : 0 < 1 - p.1 ^ 2 - p.2 ^ 2 := by linarith
  have h1q : 0 < 1 - q.1 ^ 2 - q.2 ^ 2 := by linarith
  let ap := sqrt (1 - p.1 ^ 2 - p.2 ^ 2)
  let aq := sqrt (1 - q.1 ^ 2 - q.2 ^ 2)
  have hap : 0 < ap := sqrt_pos.mpr h1p
  have haq : 0 < aq := sqrt_pos.mpr h1q
  have hap2 : ap ^ 2 = 1 - p.1 ^ 2 - p.2 ^ 2 := sq_sqrt h1p.le
  have haq2 : aq ^ 2 = 1 - q.1 ^ 2 - q.2 ^ 2 := sq_sqrt h1q.le
  have hcs : p.1 * q.1 + p.2 * q.2 + ap * aq ≤ 1 := by
    have hsq : (p.1 * q.1 + p.2 * q.2 + ap * aq) ^ 2 ≤
        (p.1 ^ 2 + p.2 ^ 2 + ap ^ 2) * (q.1 ^ 2 + q.2 ^ 2 + aq ^ 2) := by
      have hid : (p.1 ^ 2 + p.2 ^ 2 + ap ^ 2) * (q.1 ^ 2 + q.2 ^ 2 + aq ^ 2) -
          (p.1 * q.1 + p.2 * q.2 + ap * aq) ^ 2 =
          (p.1 * q.2 - p.2 * q.1) ^ 2 + (p.1 * aq - ap * q.1) ^ 2 + (p.2 * aq - ap * q.2) ^ 2 := by ring
      nlinarith [sq_nonneg (p.1 * q.2 - p.2 * q.1), sq_nonneg (p.1 * aq - ap * q.1), sq_nonneg (p.2 * aq - ap * q.2)]
    have h1 : p.1 ^ 2 + p.2 ^ 2 + ap ^ 2 = 1 := by linarith
    have h2 : q.1 ^ 2 + q.2 ^ 2 + aq ^ 2 = 1 := by linarith
    rw [h1, h2, mul_one] at hsq
    nlinarith [sq_nonneg (p.1 * q.1 + p.2 * q.2 + ap * aq - 1)]
  have hdiff : 1 - x.1 ^ 2 - x.2 ^ 2 - ((1 - s) * ap + s * aq) ^ 2 =
      2 * s * (1 - s) * (1 - p.1 * q.1 - p.2 * q.2 - ap * aq) := by
    dsimp [x]; linear_combination -((1 - s) ^ 2 * hap2 + s ^ 2 * haq2)
  have hge0 : 0 ≤ 2 * s * (1 - s) * (1 - p.1 * q.1 - p.2 * q.2 - ap * aq) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hs0) (by linarith)) (by linarith)
  have hlin_pos : 0 < (1 - s) * ap + s * aq := by
    rcases hs0.eq_or_lt with rfl | hs_pos
    · linarith
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hap.le) (mul_pos hs_pos haq)
  have h1x : 0 < 1 - x.1 ^ 2 - x.2 ^ 2 := by nlinarith [sq_pos_of_pos hlin_pos]
  refine ⟨by linarith, ?_⟩
  rw [← sqrt_sq hlin_pos.le]
  exact sqrt_le_sqrt (by linarith)

set_option maxHeartbeats 600000 in
/-- Every triangle t ∈ Tin has a finite hyperbolic circumcenter O ∈ H² with empty circumcircle. -/
lemma Tin_finite_circumcenter {n : ℕ} {d : ℝ} (hd : 0 < d) {p : Fin n → Vec3}
    (hp : ∀ i, isHPoint (p i)) (hsep : ∀ i j : Fin n, i ≠ j → cosh d ≤ mink (p i) (p j))
    (D : ValidTri (fun i => klein (p i)))
    (hdel : ∀ t ∈ D.tris, ∀ m : Fin n,
      planeVal (klein (p t.1)) (klein (p t.2.1)) (klein (p t.2.2))
        (liftZ (p t.1)) (liftZ (p t.2.1)) (liftZ (p t.2.2)) (klein (p m)) ≤ liftZ (p m))
    (Tin : Finset (Fin n × Fin n × Fin n)) (hTin_sub : Tin ⊆ D.tris)
    (hbd_contact : ∀ e ∈ hullDirEdges Tin, mink (p e.1) (p e.2) = cosh d)
    {t : Fin n × Fin n × Fin n} (ht : t ∈ Tin) :
    ∃ O : Vec3, isHPoint O ∧
      mink O (p t.1) = mink O (p t.2.1) ∧ mink O (p t.1) = mink O (p t.2.2) ∧
      ∀ m : Fin n, mink O (p t.1) ≤ mink O (p m) := by
  let Q : Fin n → ℝ × ℝ := fun i => klein (p i)
  let u1 := p t.1; let u2 := p t.2.1; let u3 := p t.2.2
  have hu1 := hp t.1; have hu2 := hp t.2.1; have hu3 := hp t.2.2
  have ht1 : 0 < u1.t := by linarith [hu1.1]
  have ht2 : 0 < u2.t := by linarith [hu2.1]
  have ht3 : 0 < u3.t := by linarith [hu3.1]
  have hcan := D.canon t (hTin_sub ht)
  have hΔ_pos : 0 < det3 u1 u2 u3 := by
    have h := hcan.2.2
    rw [orient_klein hu1 hu2 hu3] at h
    exact (div_pos_iff_of_pos_right (mul_pos (mul_pos ht1 ht2) ht3)).mp h
  let Δ := det3 u1 u2 u3
  let N : Vec3 :=
    ⟨-((u2.y * u3.t - u2.t * u3.y) + (u3.y * u1.t - u3.t * u1.y) + (u1.y * u2.t - u1.t * u2.y)),
      (u2.x * u3.t - u2.t * u3.x) + (u3.x * u1.t - u3.t * u1.x) + (u1.x * u2.t - u1.t * u2.x),
      (u2.x * u3.y - u2.y * u3.x) + (u3.x * u1.y - u3.y * u1.x) + (u1.x * u2.y - u1.y * u2.x)⟩
  have hmink_N : ∀ v : Vec3, mink N v = det3 v u2 u3 + det3 u1 v u3 + det3 u1 u2 v := by
    intro v; dsimp [N, mink, det3]; ring
  clear_value N
  have hNu1 : mink N u1 = Δ := by rw [hmink_N]; dsimp [Δ, det3]; ring
  have hNu2 : mink N u2 = Δ := by rw [hmink_N]; dsimp [Δ, det3]; ring
  have hNu3 : mink N u3 = Δ := by rw [hmink_N]; dsimp [Δ, det3]; ring
  have hNm_ge : ∀ m : Fin n, Δ ≤ mink N (p m) := by
    intro m
    have hm := hp m; have htm : 0 < (p m).t := by linarith [hm.1]
    have hle := hdel t (hTin_sub ht) m
    have hP_eq : planeVal (klein u1) (klein u2) (klein u3) (liftZ u1) (liftZ u2) (liftZ u3) (klein (p m)) =
        -(mink N (p m)) / ((p m).t * Δ) := by
      dsimp [planeVal, liftZ]
      have ht1' : (p t.1).t ≠ 0 := ht1.ne'
      have ht2' : (p t.2.1).t ≠ 0 := ht2.ne'
      have ht3' : (p t.2.2).t ≠ 0 := ht3.ne'
      rw [orient_klein hm hu2 hu3, orient_klein hu1 hm hu3, orient_klein hu1 hu2 hm, orient_klein hu1 hu2 hu3, hmink_N]
      dsimp [Δ, u1, u2, u3] at hΔ_pos ⊢; field_simp [ht1', ht2', ht3', htm.ne', hΔ_pos.ne']; ring
    rw [hP_eq] at hle; dsimp [liftZ] at hle
    have h1 := (div_le_div_iff₀ (mul_pos htm hΔ_pos) htm).mp hle
    nlinarith only [h1, htm]
  -- Prove 0 < mink N N by contradiction using ray_exits_tri_set on Tin
  have hNN_pos : 0 < mink N N := by
    by_contra hNN_le; push Not at hNN_le
    have hN_xy_pos : 0 < N.x ^ 2 + N.y ^ 2 := by
      by_contra hxy; push Not at hxy
      have hx0 : N.x = 0 := by nlinarith [sq_nonneg N.x, sq_nonneg N.y]
      have hy0 : N.y = 0 := by nlinarith [sq_nonneg N.x, sq_nonneg N.y]
      have ht0 : N.t = 0 := by dsimp [mink] at hNN_le; nlinarith [sq_nonneg N.t, hx0, hy0]
      have h0 : mink N u1 = 0 := by dsimp [mink]; rw [hx0, hy0, ht0]; ring
      linarith [hNu1, hΔ_pos]
    let rN := sqrt (N.x ^ 2 + N.y ^ 2)
    have hrN_pos : 0 < rN := sqrt_pos.mpr hN_xy_pos
    have hrN_sq : rN ^ 2 = N.x ^ 2 + N.y ^ 2 := sq_sqrt hN_xy_pos.le
    have hNt_le : N.t ≤ rN := by
      have h1 : N.t ^ 2 ≤ rN ^ 2 := by dsimp [mink] at hNN_le; linarith
      nlinarith [sq_nonneg (N.t - rN), hrN_pos]
    have hcd2_pos : 0 < cosh (d / 2) := cosh_pos _
    let c_thr := Δ / cosh (d / 2)
    have hc_thr_pos : 0 < c_thr := div_pos hΔ_pos hcd2_pos
    let Hneg : ℝ × ℝ → Prop := fun q =>
      q.1 ^ 2 + q.2 ^ 2 < 1 ∧ N.t - N.x * q.1 - N.y * q.2 < c_thr * sqrt (1 - q.1 ^ 2 - q.2 ^ 2)
    -- 1. Hneg is convex
    have hHneg_conv : ∀ q0 q1 : ℝ × ℝ, Hneg q0 → Hneg q1 → ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        Hneg ((1 - s) * q0.1 + s * q1.1, (1 - s) * q0.2 + s * q1.2) := by
      intro q0 q1 h0 h1 s hs0 hs1
      obtain ⟨hlt, hconc⟩ := sqrt_one_sub_sq_concave h0.1 h1.1 hs0 hs1
      refine ⟨hlt, ?_⟩
      have haff : N.t - N.x * ((1 - s) * q0.1 + s * q1.1) - N.y * ((1 - s) * q0.2 + s * q1.2) =
          (1 - s) * (N.t - N.x * q0.1 - N.y * q0.2) + s * (N.t - N.x * q1.1 - N.y * q1.2) := by ring
      rw [haff]
      have hstrict : (1 - s) * (N.t - N.x * q0.1 - N.y * q0.2) + s * (N.t - N.x * q1.1 - N.y * q1.2) <
          (1 - s) * (c_thr * sqrt (1 - q0.1 ^ 2 - q0.2 ^ 2)) +
          s * (c_thr * sqrt (1 - q1.1 ^ 2 - q1.2 ^ 2)) := by
        rcases hs0.eq_or_lt with rfl | hs_pos
        · simp [h0.2]
        · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h0.2.le (by linarith))
            (mul_lt_mul_of_pos_left h1.2 hs_pos)
      have hle2 : (1 - s) * (c_thr * sqrt (1 - q0.1 ^ 2 - q0.2 ^ 2)) +
          s * (c_thr * sqrt (1 - q1.1 ^ 2 - q1.2 ^ 2)) ≤
          c_thr * sqrt (1 - ((1 - s) * q0.1 + s * q1.1) ^ 2 - ((1 - s) * q0.2 + s * q1.2) ^ 2) := by
        have hfac : (1 - s) * (c_thr * sqrt (1 - q0.1 ^ 2 - q0.2 ^ 2)) +
            s * (c_thr * sqrt (1 - q1.1 ^ 2 - q1.2 ^ 2)) =
            c_thr * ((1 - s) * sqrt (1 - q0.1 ^ 2 - q0.2 ^ 2) + s * sqrt (1 - q1.1 ^ 2 - q1.2 ^ 2)) := by ring
        rw [hfac]; exact mul_le_mul_of_nonneg_left hconc hc_thr_pos.le
      linarith
    -- 2. X0 = klein(u1 + u2 + u3) ∈ triOpen Q t ∧ Hneg X0
    let St := u1.t + u2.t + u3.t
    have hSt_pos : 0 < St := by dsimp [St]; linarith
    let X0 : ℝ × ℝ := ((u1.x + u2.x + u3.x) / St, (u1.y + u2.y + u3.y) / St)
    have hX0_open : X0 ∈ triOpen Q t := by
      rw [triOpen_iff_edges]
      have hX0_bary : X0.1 = (u1.t / St) * (Q t.1).1 + (u2.t / St) * (Q t.2.1).1 + (u3.t / St) * (Q t.2.2).1 ∧
          X0.2 = (u1.t / St) * (Q t.1).2 + (u2.t / St) * (Q t.2.1).2 + (u3.t / St) * (Q t.2.2).2 := by
        have ht1' : (p t.1).t ≠ 0 := ht1.ne'
        have ht2' : (p t.2.1).t ≠ 0 := ht2.ne'
        have ht3' : (p t.2.2).t ≠ 0 := ht3.ne'
        dsimp [X0, Q, klein, u1, u2, u3]
        constructor <;> field_simp [ht1', ht2', ht3', hSt_pos.ne']
      have h1 : orient (Q t.1) (Q t.2.1) X0 = (u3.t / St) * orient (Q t.1) (Q t.2.1) (Q t.2.2) := by
        dsimp [orient]; rw [hX0_bary.1, hX0_bary.2]; dsimp [St]; field_simp [hSt_pos.ne']; ring
      have h2 : orient (Q t.2.1) (Q t.2.2) X0 = (u1.t / St) * orient (Q t.1) (Q t.2.1) (Q t.2.2) := by
        dsimp [orient]; rw [hX0_bary.1, hX0_bary.2]; dsimp [St]; field_simp [hSt_pos.ne']; ring
      have h3 : orient (Q t.2.2) (Q t.1) X0 = (u2.t / St) * orient (Q t.1) (Q t.2.1) (Q t.2.2) := by
        dsimp [orient]; rw [hX0_bary.1, hX0_bary.2]; dsimp [St]; field_simp [hSt_pos.ne']; ring
      exact ⟨by rw [h1]; exact mul_pos (div_pos ht3 hSt_pos) hcan.2.2,
             by rw [h2]; exact mul_pos (div_pos ht1 hSt_pos) hcan.2.2,
             by rw [h3]; exact mul_pos (div_pos ht2 hSt_pos) hcan.2.2⟩
    have hX0_Hneg : Hneg X0 := by
      have hne12 : t.1 ≠ t.2.1 := hcan.1.ne
      have hne13 : t.1 ≠ t.2.2 := hcan.2.1.ne
      have hne23 : t.2.1 ≠ t.2.2 := fun h => by rw [h, orient_self_right] at hcan; linarith [hcan.2.2]
      have hm12 : cosh d ≤ mink u1 u2 := hsep t.1 t.2.1 hne12
      have hm23 : cosh d ≤ mink u2 u3 := hsep t.2.1 t.2.2 hne23
      have hm13 : cosh d ≤ mink u1 u3 := hsep t.1 t.2.2 hne13
      have hnorm_id : St ^ 2 - (u1.x + u2.x + u3.x) ^ 2 - (u1.y + u2.y + u3.y) ^ 2 =
          3 + 2 * (mink u1 u2 + mink u2 u3 + mink u1 u3) := by
        dsimp [St, mink]; linear_combination hu1.2 + hu2.2 + hu3.2
      have hcd_gt1 : 1 < cosh d := one_lt_cosh.mpr hd.ne'
      have hnorm_ge : 3 + 6 * cosh d ≤ St ^ 2 - (u1.x + u2.x + u3.x) ^ 2 - (u1.y + u2.y + u3.y) ^ 2 := by linarith
      have h1_sub_X0 : 1 - X0.1 ^ 2 - X0.2 ^ 2 =
          (St ^ 2 - (u1.x + u2.x + u3.x) ^ 2 - (u1.y + u2.y + u3.y) ^ 2) / St ^ 2 := by
        dsimp [X0]; field_simp [hSt_pos.ne']
      have h1_sub_pos : 0 < 1 - X0.1 ^ 2 - X0.2 ^ 2 := by
        rw [h1_sub_X0]; exact div_pos (by linarith) (sq_pos_of_pos hSt_pos)
      refine ⟨by linarith, ?_⟩
      have hlhs : N.t - N.x * X0.1 - N.y * X0.2 = 3 * Δ / St := by
        dsimp [X0]; field_simp [hSt_pos.ne']
        dsimp [St]; dsimp [mink] at hNu1 hNu2 hNu3
        linear_combination hNu1 + hNu2 + hNu3
      rw [hlhs]
      have hcosh_d : cosh d = 2 * cosh (d / 2) ^ 2 - 1 := by
        have : cosh d = cosh (2 * (d / 2)) := by congr 1; ring
        rw [this, cosh_two_mul]; linarith [cosh_sq_sub_sinh_sq (d / 2)]
      have hsq_lt : (3 * Δ / St) ^ 2 < (c_thr * sqrt (1 - X0.1 ^ 2 - X0.2 ^ 2)) ^ 2 := by
        rw [mul_pow, sq_sqrt h1_sub_pos.le, h1_sub_X0]
        dsimp [c_thr]
        rw [div_pow, div_pow, div_mul_div_comm, div_lt_div_iff₀ (sq_pos_of_pos hSt_pos)
          (mul_pos (sq_pos_of_pos hcd2_pos) (sq_pos_of_pos hSt_pos))]
        have h9 : 9 * cosh (d / 2) ^ 2 < 3 + 6 * cosh d := by nlinarith only [hcosh_d, hcd_gt1]
        have hpos_fac : 0 < Δ ^ 2 * St ^ 2 := mul_pos (sq_pos_of_pos hΔ_pos) (sq_pos_of_pos hSt_pos)
        nlinarith only [h9, hnorm_ge, hpos_fac]
      have hlhs_pos : 0 < 3 * Δ / St := div_pos (by linarith) hSt_pos
      have hrhs_pos : 0 < c_thr * sqrt (1 - X0.1 ^ 2 - X0.2 ^ 2) := mul_pos hc_thr_pos (sqrt_pos.mpr h1_sub_pos)
      nlinarith only [hsq_lt, hlhs_pos, hrhs_pos]
    -- 3. X1 ∉ inConv Q ∧ Hneg X1
    obtain ⟨im, _, him⟩ := Finset.exists_max_image Finset.univ (fun i : Fin n => (Q i).1 ^ 2 + (Q i).2 ^ 2)
      (Finset.univ_nonempty_iff.mpr ⟨t.1⟩)
    let Rmax := (Q im).1 ^ 2 + (Q im).2 ^ 2
    have hRmax_lt1 : Rmax < 1 := klein_norm_sq_lt_one (hp im)
    have hRmax_nn : 0 ≤ Rmax := add_nonneg (sq_nonneg _) (sq_nonneg _)
    let s1_sq := max ((Rmax + 1) / 2) (1 - c_thr ^ 2 / (4 * rN ^ 2 + 2 * c_thr ^ 2))
    have hs1_sq_gt_R : Rmax < s1_sq := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hs1_sq_pos : 0 < s1_sq := lt_of_le_of_lt hRmax_nn hs1_sq_gt_R
    have hs1_sq_lt1 : s1_sq < 1 := max_lt (by linarith) (by
      have hden : 0 < 4 * rN ^ 2 + 2 * c_thr ^ 2 := by positivity
      have hpos : 0 < c_thr ^ 2 / (4 * rN ^ 2 + 2 * c_thr ^ 2) := div_pos (sq_pos_of_pos hc_thr_pos) hden
      linarith)
    let s1 := sqrt s1_sq
    have hs1_pos : 0 < s1 := sqrt_pos.mpr hs1_sq_pos
    have hs1_sq_eq : s1 ^ 2 = s1_sq := sq_sqrt hs1_sq_pos.le
    have hs1_lt1 : s1 < 1 := by nlinarith [hs1_sq_eq, hs1_sq_lt1, hs1_pos]
    let X1 : ℝ × ℝ := (s1 * N.x / rN, s1 * N.y / rN)
    have hX1_norm : X1.1 ^ 2 + X1.2 ^ 2 = s1_sq := by
      dsimp [X1]; field_simp [hrN_pos.ne']
      rw [← hs1_sq_eq]; linear_combination -s1 ^ 2 * hrN_sq
    have hX1_not_conv : ¬ inConv Q X1 := by
      rintro ⟨c, hc0, hc1, hcx, hcy⟩
      -- Convexity of x.1^2 + x.2^2: X1.1^2 + X1.2^2 ≤ ∑ c i * (Q i.1^2 + Q i.2^2) ≤ Rmax
      have hconv_sq : X1.1 ^ 2 + X1.2 ^ 2 ≤ ∑ i : Fin n, c i * ((Q i).1 ^ 2 + (Q i).2 ^ 2) := by
        have hdiff : (∑ i : Fin n, c i * ((Q i).1 ^ 2 + (Q i).2 ^ 2)) - (X1.1 ^ 2 + X1.2 ^ 2) =
            ∑ i : Fin n, c i * (((Q i).1 - X1.1) ^ 2 + ((Q i).2 - X1.2) ^ 2) := by
          have hexp : ∀ i : Fin n, c i * (((Q i).1 - X1.1) ^ 2 + ((Q i).2 - X1.2) ^ 2) =
              c i * ((Q i).1 ^ 2 + (Q i).2 ^ 2) - 2 * X1.1 * (c i * (Q i).1) -
              2 * X1.2 * (c i * (Q i).2) + c i * (X1.1 ^ 2 + X1.2 ^ 2) := fun i => by ring
          simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
            hcx, hcy, hc1, one_mul]
          ring
        have hnn : 0 ≤ ∑ i : Fin n, c i * (((Q i).1 - X1.1) ^ 2 + ((Q i).2 - X1.2) ^ 2) :=
          Finset.sum_nonneg fun i _ => mul_nonneg (hc0 i) (add_nonneg (sq_nonneg _) (sq_nonneg _))
        linarith
      have hle_R : ∑ i : Fin n, c i * ((Q i).1 ^ 2 + (Q i).2 ^ 2) ≤ Rmax := by
        calc ∑ i : Fin n, c i * ((Q i).1 ^ 2 + (Q i).2 ^ 2)
            ≤ ∑ i : Fin n, c i * Rmax := Finset.sum_le_sum fun i _ =>
                mul_le_mul_of_nonneg_left (him i (Finset.mem_univ _)) (hc0 i)
          _ = (∑ i : Fin n, c i) * Rmax := (Finset.sum_mul _ _ _).symm
          _ = Rmax := by rw [hc1, one_mul]
      linarith [hX1_norm, hs1_sq_gt_R]
    have hX1_Hneg : Hneg X1 := by
      refine ⟨by linarith [hX1_norm, hs1_sq_lt1], ?_⟩
      have hlhs : N.t - N.x * X1.1 - N.y * X1.2 = N.t - s1 * rN := by
        dsimp [X1]; field_simp [hrN_pos.ne']
        linear_combination s1 * hrN_sq
      rw [hlhs, sub_sub, hX1_norm]
      have hle_lhs : N.t - s1 * rN ≤ rN * (1 - s1) := by nlinarith [hNt_le]
      have h1s_pos : 0 < 1 - s1 := by linarith
      have h1s_sq_pos : 0 < 1 - s1_sq := by linarith
      have h1s_le : 1 - s1 ≤ 1 - s1_sq := by rw [← hs1_sq_eq]; nlinarith [hs1_pos, hs1_lt1]
      have h1s_sq_le : 1 - s1_sq ≤ c_thr ^ 2 / (4 * rN ^ 2 + 2 * c_thr ^ 2) := by
        have := le_max_right ((Rmax + 1) / 2) (1 - c_thr ^ 2 / (4 * rN ^ 2 + 2 * c_thr ^ 2))
        dsimp [s1_sq]; linarith
      have hden_pos : 0 < 4 * rN ^ 2 + 2 * c_thr ^ 2 := by positivity
      have hrN_mul : rN ^ 2 * (1 - s1_sq) < c_thr ^ 2 := by
        have h1 : rN ^ 2 * (1 - s1_sq) ≤ rN ^ 2 * (c_thr ^ 2 / (4 * rN ^ 2 + 2 * c_thr ^ 2)) :=
          mul_le_mul_of_nonneg_left h1s_sq_le (sq_nonneg _)
        have h2 : rN ^ 2 * (c_thr ^ 2 / (4 * rN ^ 2 + 2 * c_thr ^ 2)) < c_thr ^ 2 := by
          rw [mul_div_assoc', div_lt_iff₀ hden_pos]
          nlinarith [sq_pos_of_pos hrN_pos, sq_pos_of_pos hc_thr_pos]
        linarith
      have hsq_lt : (rN * (1 - s1)) ^ 2 < (c_thr * sqrt (1 - s1_sq)) ^ 2 := by
        rw [mul_pow, mul_pow, sq_sqrt h1s_sq_pos.le]
        have h1 : (1 - s1) ^ 2 ≤ (1 - s1_sq) ^ 2 := by nlinarith [h1s_pos, h1s_le]
        calc rN ^ 2 * (1 - s1) ^ 2 ≤ rN ^ 2 * (1 - s1_sq) ^ 2 :=
              mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
          _ = (rN ^ 2 * (1 - s1_sq)) * (1 - s1_sq) := by ring
          _ < c_thr ^ 2 * (1 - s1_sq) := mul_lt_mul_of_pos_right hrN_mul h1s_sq_pos
      have hrhs_pos : 0 < c_thr * sqrt (1 - s1_sq) := mul_pos hc_thr_pos (sqrt_pos.mpr h1s_sq_pos)
      have hpos_l : 0 < rN * (1 - s1) := mul_pos hrN_pos h1s_pos
      nlinarith only [hle_lhs, hsq_lt, hrhs_pos, hpos_l]
    -- 4. Perturb X0 inside triOpen Q t ∩ Hneg and apply ray_exits_tri_set on Tin
    have hHneg_open : ∃ r > 0, ∀ y : ℝ × ℝ, |y.1 - X0.1| < r → |y.2 - X0.2| < r → Hneg y := by
      have hc1 : Continuous (fun y : ℝ × ℝ => y.1 ^ 2 + y.2 ^ 2) := by fun_prop
      have hc2 : Continuous (fun y : ℝ × ℝ => N.t - N.x * y.1 - N.y * y.2 - c_thr * sqrt (1 - y.1 ^ 2 - y.2 ^ 2)) := by
        fun_prop
      have hev1 : ∀ᶠ y in nhds X0, y.1 ^ 2 + y.2 ^ 2 < 1 :=
        hc1.continuousAt.eventually (gt_mem_nhds hX0_Hneg.1)
      have hev2 : ∀ᶠ y in nhds X0, N.t - N.x * y.1 - N.y * y.2 - c_thr * sqrt (1 - y.1 ^ 2 - y.2 ^ 2) < 0 :=
        hc2.continuousAt.eventually (gt_mem_nhds (sub_neg.mpr hX0_Hneg.2))
      have hall := hev1.and hev2
      rw [Metric.eventually_nhds_iff] at hall
      obtain ⟨r, hr, hball⟩ := hall
      refine ⟨r, hr, fun y hy1 hy2 => ?_⟩
      have hd : dist y X0 < r := by
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]; exact ⟨hy1, hy2⟩
      obtain ⟨a, b⟩ := hball hd
      exact ⟨a, by linarith⟩
    have hX0_ne_X1 : X0 ≠ X1 := fun h => hX1_not_conv (h ▸ triClosed_subset_inConv hcan.2.2
      (triClosed_iff_edges.mpr (by have := triOpen_iff_edges.mp hX0_open; exact ⟨this.1.le, this.2.1.le, this.2.2.le⟩)))
    have hX1_ne : ∀ v : Fin n, Q v ≠ X1 := fun v h => hX1_not_conv (h ▸ mem_inConv_pt Q v)
    obtain ⟨X0', hX0'_open, hX0'_Hneg, havoid⟩ := exists_avoiding_pt hX0_open hX0_ne_X1 hX1_ne hHneg_open
    have hX0'_cl : X0' ∈ triClosed Q t := by
      have := triOpen_iff_edges.mp hX0'_open
      exact triClosed_iff_edges.mpr ⟨this.1.le, this.2.1.le, this.2.2.le⟩
    have hX1_not_tri : ∀ t' ∈ Tin, X1 ∉ triClosed Q t' := fun t' ht' hm =>
      hX1_not_conv (triClosed_subset_inConv (D.canon t' (hTin_sub ht')).2.2 hm)
    obtain ⟨tstar, u, v, sstar, lam, htstar, huv, hnot_opp, hs0, hs1, hlam0, hlam1, hseg_eq, _⟩ :=
      ray_exits_tri_set D Tin hTin_sub ⟨t, ht, hX0'_cl⟩ hX1_not_tri havoid
    have hseg_Hneg : Hneg ((1 - lam) * (Q u).1 + lam * (Q v).1, (1 - lam) * (Q u).2 + lam * (Q v).2) := by
      rw [← hseg_eq]
      have hrew : (X0'.1 + sstar * (X1.1 - X0'.1), X0'.2 + sstar * (X1.2 - X0'.2)) =
          ((1 - sstar) * X0'.1 + sstar * X1.1, (1 - sstar) * X0'.2 + sstar * X1.2) :=
        Prod.ext (by ring) (by ring)
      rw [hrew]; exact hHneg_conv X0' X1 hX0'_Hneg hX1_Hneg sstar hs0 hs1.le
    have huv_bd : (u, v) ∈ hullDirEdges Tin :=
      Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨tstar, htstar, huv⟩, hnot_opp⟩
    have hcontact_uv : mink (p u) (p v) = cosh d := hbd_contact (u, v) huv_bd
    -- 5. Contradict hseg_Hneg using AM-GM along edge uv (length d)!
    have hu := hp u; have hv := hp v
    have htu : 0 < (p u).t := by linarith [hu.1]
    have htv : 0 < (p v).t := by linarith [hv.1]
    let α := (1 - lam) / (p u).t
    let β := lam / (p v).t
    have hα : 0 < α := div_pos (by linarith) htu
    have hβ : 0 < β := div_pos hlam0 htv
    let P : ℝ × ℝ := ((1 - lam) * (Q u).1 + lam * (Q v).1, (1 - lam) * (Q u).2 + lam * (Q v).2)
    have hPt : α * (p u).t + β * (p v).t = 1 := by
      dsimp [α, β]; rw [div_mul_cancel₀ _ htu.ne', div_mul_cancel₀ _ htv.ne']; ring
    have hPx : α * (p u).x + β * (p v).x = P.1 := by dsimp [α, β, P, Q, klein]; ring
    have hPy : α * (p u).y + β * (p v).y = P.2 := by dsimp [α, β, P, Q, klein]; ring
    have hcosh_d : cosh d = 2 * cosh (d / 2) ^ 2 - 1 := by
      have : cosh d = cosh (2 * (d / 2)) := by congr 1; ring
      rw [this, cosh_two_mul]; linarith [cosh_sq_sub_sinh_sq (d / 2)]
    have h1_sub_P : 1 - P.1 ^ 2 - P.2 ^ 2 = α ^ 2 + β ^ 2 + 2 * α * β * cosh d := by
      have h1_eq : (α * (p u).t + β * (p v).t) ^ 2 - (α * (p u).x + β * (p v).x) ^ 2 -
          (α * (p u).y + β * (p v).y) ^ 2 = α ^ 2 + β ^ 2 + 2 * α * β * cosh d := by
        dsimp [mink] at hcontact_uv
        linear_combination α ^ 2 * hu.2 + β ^ 2 * hv.2 + 2 * α * β * hcontact_uv
      rw [hPt, hPx, hPy, one_pow] at h1_eq; exact h1_eq
    have hcd2_ge1 : 1 ≤ cosh (d / 2) ^ 2 := by
      have h1 := one_le_cosh (d / 2); nlinarith only [h1]
    have h1_sub_P_le : 1 - P.1 ^ 2 - P.2 ^ 2 ≤ ((α + β) * cosh (d / 2)) ^ 2 := by
      rw [h1_sub_P, hcosh_d]
      have hid : ((α + β) * cosh (d / 2)) ^ 2 - (α ^ 2 + β ^ 2 + 2 * α * β * (2 * cosh (d / 2) ^ 2 - 1)) =
          (α - β) ^ 2 * (cosh (d / 2) ^ 2 - 1) := by ring
      have hnn : 0 ≤ (α - β) ^ 2 * (cosh (d / 2) ^ 2 - 1) := mul_nonneg (sq_nonneg _) (by linarith)
      linarith
    have hsqrt_le : sqrt (1 - P.1 ^ 2 - P.2 ^ 2) ≤ (α + β) * cosh (d / 2) := by
      rw [← sqrt_sq (mul_nonneg (by linarith) hcd2_pos.le)]
      exact sqrt_le_sqrt h1_sub_P_le
    have hNP_ge : (α + β) * Δ ≤ N.t - N.x * P.1 - N.y * P.2 := by
      have hid : N.t - N.x * P.1 - N.y * P.2 = α * mink N (p u) + β * mink N (p v) := by
        have h1 : N.t * (α * (p u).t + β * (p v).t) - N.x * (α * (p u).x + β * (p v).x) -
            N.y * (α * (p u).y + β * (p v).y) = α * mink N (p u) + β * mink N (p v) := by
          dsimp [mink]; ring
        rw [hPt, mul_one, hPx, hPy] at h1; exact h1
      rw [hid]
      have h1 := hNm_ge u; have h2 := hNm_ge v
      nlinarith only [h1, h2, hα, hβ]
    have hcthr_eq : c_thr * ((α + β) * cosh (d / 2)) = (α + β) * Δ := by
      dsimp [c_thr]; field_simp [hcd2_pos.ne']
    have hcontra := hseg_Hneg.2
    have hrhs_le : c_thr * sqrt (1 - P.1 ^ 2 - P.2 ^ 2) ≤ (α + β) * Δ := by
      rw [← hcthr_eq]; exact mul_le_mul_of_nonneg_left hsqrt_le hc_thr_pos.le
    linarith
  -- Now 0 < mink N N ⇒ 0 < N.t and O = N / √(mink N N) is the finite hyperbolic circumcenter!
  let sN := sqrt (mink N N)
  have hsN_pos : 0 < sN := sqrt_pos.mpr hNN_pos
  have hsN_sq : sN ^ 2 = mink N N := sq_sqrt hNN_pos.le
  have hNt_pos : 0 < N.t := by
    by_contra hle; push Not at hle
    have hneg_t : 0 < -N.t := by
      have h1 : N.t ^ 2 > N.x ^ 2 + N.y ^ 2 := by dsimp [mink] at hNN_pos; linarith
      have hne : N.t ≠ 0 := by intro h; rw [h] at h1; nlinarith [sq_nonneg N.x, sq_nonneg N.y]
      exact neg_pos.mpr (lt_of_le_of_ne hle hne)
    let Mneg : Vec3 := ⟨-N.x / sN, -N.y / sN, -N.t / sN⟩
    have hMneg_eq : Mneg.t ^ 2 - Mneg.x ^ 2 - Mneg.y ^ 2 = 1 := by
      dsimp [Mneg]; field_simp [hsN_pos.ne']; dsimp [mink] at hsN_sq; linarith
    have hMneg_pt : isHPoint Mneg := by
      refine ⟨?_, hMneg_eq⟩
      have hpos : 0 < Mneg.t := div_pos hneg_t hsN_pos
      have h1 : 1 ≤ Mneg.t ^ 2 := by nlinarith [sq_nonneg Mneg.x, sq_nonneg Mneg.y, hMneg_eq]
      nlinarith [sq_nonneg (Mneg.t - 1), hpos, h1]
    have hge1 := mink_ge_one hMneg_pt hu1
    have hval : mink Mneg u1 = -(mink N u1) / sN := by dsimp [Mneg, mink]; ring
    rw [hval, hNu1] at hge1
    have hneg : -Δ / sN < 0 := div_neg_of_neg_of_pos (by linarith) hsN_pos
    linarith
  let O : Vec3 := ⟨N.x / sN, N.y / sN, N.t / sN⟩
  have hO_eq : O.t ^ 2 - O.x ^ 2 - O.y ^ 2 = 1 := by
    dsimp [O]; field_simp [hsN_pos.ne']; dsimp [mink] at hsN_sq; linarith
  have hO_pt : isHPoint O := by
    refine ⟨?_, hO_eq⟩
    have hpos : 0 < O.t := div_pos hNt_pos hsN_pos
    have h1 : 1 ≤ O.t ^ 2 := by nlinarith [sq_nonneg O.x, sq_nonneg O.y, hO_eq]
    nlinarith [sq_nonneg (O.t - 1), hpos, h1]
  have hmink_O : ∀ v : Vec3, mink O v = mink N v / sN := fun v => by dsimp [O, mink]; ring
  refine ⟨O, hO_pt, ?_, ?_, ?_⟩
  · rw [hmink_O, hmink_O, hNu1, hNu2]
  · rw [hmink_O, hmink_O, hNu1, hNu3]
  · intro m; rw [hmink_O, hmink_O, hNu1]; exact div_le_div_of_nonneg_right (hNm_ge m) hsN_pos.le


/-! ### Part 6D: Vertex star angles, edge-grouped area bound, strong induction, and OMA.solution -/

def invVec3 (u : Vec3) : Vec3 := ⟨-u.x, -u.y, u.t⟩

lemma boost_inv_right {u w : Vec3} (hu : isHPoint u) :
    boost u (boost (invVec3 u) w) = w := by
  have ht1 : u.t + 1 ≠ 0 := by linarith [hu.1]
  let s := u.x * w.x + u.y * w.y
  let v := boost (invVec3 u) w
  have hvx : v.x = w.x + u.x * (s / (u.t + 1) + w.t) := by
    dsimp [v, boost, invVec3, s]; ring
  have hvy : v.y = w.y + u.y * (s / (u.t + 1) + w.t) := by
    dsimp [v, boost, invVec3, s]; ring
  have hvt : v.t = u.t * w.t + s := by
    dsimp [v, boost, invVec3, s]; ring
  have hdot : u.x * v.x + u.y * v.y = u.t * s + (u.t ^ 2 - 1) * w.t := by
    rw [hvx, hvy]
    have hsq : u.x ^ 2 + u.y ^ 2 = u.t ^ 2 - 1 := by linarith [hu.2]
    field_simp [ht1]
    dsimp [s]
    linear_combination -(u.x * w.x + u.y * w.y + (u.t + 1) * w.t) * hu.2
  change boost u v = w
  apply Vec3.ext
  · dsimp [boost]; rw [hdot, hvt, hvx]; field_simp [ht1]; ring
  · dsimp [boost]; rw [hdot, hvt, hvy]; field_simp [ht1]; ring
  · dsimp [boost]; rw [hvt]; linear_combination -hdot

lemma orient_klein_tpos {u v w : Vec3} (hu : 0 < u.t) (hv : 0 < v.t) (hw : 0 < w.t) :
    orient (klein u) (klein v) (klein w) = det3 u v w / (u.t * v.t * w.t) := by
  dsimp [orient, klein, det3]
  field_simp [hu.ne', hv.ne', hw.ne']
  ring

lemma det3_cyc (a b c : Vec3) : det3 a b c = det3 b c a := by
  dsimp [det3]; ring

lemma hAngle_of_det3_pos {u v w : Vec3} (hu : isHPoint u) (hv : isHPoint v) (hw : isHPoint w)
    (hdet : 0 < det3 u v w) :
    let z1 := hDir u v
    let z2 := hDir u w
    z1 ≠ 0 ∧ z2 ≠ 0 ∧
    0 < z1.re * z2.im - z1.im * z2.re ∧
    0 < hAngle u v w ∧ hAngle u v w < π ∧
    hAngle u v w = (z2 / z1).arg ∧
    z2 / (‖z2‖ : ℂ) = Complex.exp (↑(hAngle u v w) * Complex.I) * (z1 / (‖z1‖ : ℂ)) := by
  intro z1 z2
  have huv : u ≠ v := fun h => by subst h; have h0 : det3 u u w = 0 := (by dsimp [det3]; ring); linarith
  have huw : u ≠ w := fun h => by subst h; have h0 : det3 u v u = 0 := (by dsimp [det3]; ring); linarith
  have hz1 : z1 ≠ 0 := hDir_ne_zero hu hv huv
  have hz2 : z2 ≠ 0 := hDir_ne_zero hu hw huw
  have hcross : z1.re * z2.im - z1.im * z2.re = det3 u v w := by
    have hdb := det3_boost hu u v w
    rw [boost_self hu] at hdb
    dsimp [z1, z2, hDir]
    dsimp [det3] at hdb ⊢
    linarith
  have hcross_pos : 0 < z1.re * z2.im - z1.im * z2.re := by linarith
  have him_pos : 0 < (z2 / z1).im := by
    rw [Complex.div_im]
    have hns : 0 < Complex.normSq z1 := Complex.normSq_pos.mpr hz1
    have hnum : z2.im * z1.re - z2.re * z1.im = z1.re * z2.im - z1.im * z2.re := by ring
    rw [← sub_div, hnum]; exact div_pos hcross_pos hns
  have hdiv_ne : z2 / z1 ≠ 0 := div_ne_zero hz2 hz1
  have hsin_pos : 0 < sin (z2 / z1).arg := by
    rw [Complex.sin_arg]
    exact div_pos him_pos (norm_pos_iff.mpr hdiv_ne)
  have harg_pos : 0 < (z2 / z1).arg := by
    by_contra hle; push Not at hle
    have := sin_nonpos_of_nonpos_of_neg_pi_le hle (Complex.neg_pi_lt_arg _).le
    linarith
  have harg_lt : (z2 / z1).arg < π := by
    have hle := Complex.arg_le_pi (z2 / z1)
    exact lt_of_le_of_ne hle (fun heq => by rw [heq, sin_pi] at hsin_pos; linarith)
  have hAng_eq : hAngle u v w = (z2 / z1).arg := by
    dsimp [hAngle]; exact abs_of_pos harg_pos
  have hexp : z2 / (‖z2‖ : ℂ) = Complex.exp (↑(hAngle u v w) * Complex.I) * (z1 / (‖z1‖ : ℂ)) := by
    have hpolar := Complex.norm_mul_exp_arg_mul_I (z2 / z1)
    rw [← hAng_eq, norm_div] at hpolar
    have hn1 : (‖z1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz1)
    have hn2 : (‖z2‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz2)
    have hpolar' : z2 / z1 = ((‖z2‖ : ℂ) / (‖z1‖ : ℂ)) * Complex.exp (↑(hAngle u v w) * Complex.I) := by
      simpa [Complex.ofReal_div] using hpolar.symm
    field_simp [hz1, hn1, hn2] at hpolar' ⊢
    linear_combination hpolar'
  exact ⟨hz1, hz2, hcross_pos, hAng_eq ▸ harg_pos, hAng_eq ▸ harg_lt, hAng_eq, hexp⟩

/-- Any non-empty subset of triangles in a ValidTri has a non-empty boundary. -/
lemma hullDirEdges_subset_nonempty {n : ℕ} (hn : 3 ≤ n) {Q : Fin n → ℝ × ℝ} (D : ValidTri Q)
    (S : Finset (Fin n × Fin n × Fin n)) (hS : S ⊆ D.tris) (hne : S.Nonempty) :
    (hullDirEdges S).Nonempty := by
  obtain ⟨t0, ht0⟩ := hne
  have hcan0 := D.canon t0 (hS ht0)
  let X0 : ℝ × ℝ := (((Q t0.1).1 + (Q t0.2.1).1 + (Q t0.2.2).1) / 3,
                      ((Q t0.1).2 + (Q t0.2.1).2 + (Q t0.2.2).2) / 3)
  have hX0_open : X0 ∈ triOpen Q t0 := by
    rw [triOpen_iff_edges]
    have e1 : orient (Q t0.1) (Q t0.2.1) X0 = orient (Q t0.1) (Q t0.2.1) (Q t0.2.2) / 3 := by dsimp [orient, X0]; ring
    have e2 : orient (Q t0.2.1) (Q t0.2.2) X0 = orient (Q t0.1) (Q t0.2.1) (Q t0.2.2) / 3 := by dsimp [orient, X0]; ring
    have e3 : orient (Q t0.2.2) (Q t0.1) X0 = orient (Q t0.1) (Q t0.2.1) (Q t0.2.2) / 3 := by dsimp [orient, X0]; ring
    exact ⟨by linarith [hcan0.2.2], by linarith [hcan0.2.2], by linarith [hcan0.2.2]⟩
  obtain ⟨im, _, him⟩ := Finset.exists_max_image Finset.univ (fun i : Fin n => (Q i).1)
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
  let X1 : ℝ × ℝ := ((Q im).1 + 1, 0)
  have hX1_not_conv : ¬ inConv Q X1 := by
    rintro ⟨c, hc0, hc1, hcx, _⟩
    have hle : ∑ i : Fin n, c i * (Q i).1 ≤ (Q im).1 := by
      calc ∑ i : Fin n, c i * (Q i).1 ≤ ∑ i : Fin n, c i * (Q im).1 :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (him i (Finset.mem_univ _)) (hc0 i)
        _ = (∑ i : Fin n, c i) * (Q im).1 := (Finset.sum_mul _ _ _).symm
        _ = (Q im).1 := by rw [hc1, one_mul]
    dsimp [X1] at hcx; linarith
  have hX0_ne_X1 : X0 ≠ X1 := fun h => hX1_not_conv (h ▸ triClosed_subset_inConv hcan0.2.2
    (triClosed_iff_edges.mpr (by have := triOpen_iff_edges.mp hX0_open; exact ⟨this.1.le, this.2.1.le, this.2.2.le⟩)))
  have hX1_ne : ∀ v : Fin n, Q v ≠ X1 := fun v h => hX1_not_conv (h ▸ mem_inConv_pt Q v)
  obtain ⟨X0', hX0'_open, _, havoid⟩ := exists_avoiding_pt hX0_open hX0_ne_X1 hX1_ne
    (P := fun _ => True) ⟨1, one_pos, fun _ _ _ => trivial⟩
  have hX0'_cl : X0' ∈ triClosed Q t0 := by
    have := triOpen_iff_edges.mp hX0'_open
    exact triClosed_iff_edges.mpr ⟨this.1.le, this.2.1.le, this.2.2.le⟩
  have hX1_not_tri : ∀ t ∈ S, X1 ∉ triClosed Q t := fun t ht hm =>
    hX1_not_conv (triClosed_subset_inConv (D.canon t (hS ht)).2.2 hm)
  obtain ⟨t, u, v, _, _, ht, huv, hnot_opp, _, _, _, _, _, _⟩ :=
    ray_exits_tri_set D S hS ⟨t0, ht0, hX0'_cl⟩ hX1_not_tri havoid
  exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨t, ht, huv⟩, hnot_opp⟩⟩

/-- Interior angle of triangle t at vertex v (0 if v is not a vertex of t). -/
noncomputable def triAngleAt {n : ℕ} (p : Fin n → Vec3) (t : Fin n × Fin n × Fin n) (v : Fin n) : ℝ :=
  if v = t.1 then hAngle (p t.1) (p t.2.1) (p t.2.2)
  else if v = t.2.1 then hAngle (p t.2.1) (p t.2.2) (p t.1)
  else if v = t.2.2 then hAngle (p t.2.2) (p t.1) (p t.2.1)
  else 0

/-- Outgoing and incoming neighbor of v inside a triangle t containing v. -/
def triOutAt {n : ℕ} (t : Fin n × Fin n × Fin n) (v : Fin n) : Fin n :=
  if v = t.1 then t.2.1 else if v = t.2.1 then t.2.2 else t.1

def triInAt {n : ℕ} (t : Fin n × Fin n × Fin n) (v : Fin n) : Fin n :=
  if v = t.1 then t.2.2 else if v = t.2.1 then t.1 else t.2.1

lemma tri_verts_ne {n : ℕ} {Q : Fin n → ℝ × ℝ} {D : ValidTri Q}
    {t : Fin n × Fin n × Fin n} (ht : t ∈ D.tris) :
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by
  have hcan := D.canon t ht
  refine ⟨hcan.1.ne, hcan.2.1.ne, ?_⟩
  intro h; rw [h, orient_self_right] at hcan; linarith [hcan.2.2]

lemma tri_star_basic {n : ℕ} {p : Fin n → Vec3} (hp : ∀ i, isHPoint (p i))
    {D : ValidTri (fun i => klein (p i))} {t : Fin n × Fin n × Fin n} (ht : t ∈ D.tris)
    {v : Fin n} (hv : v = t.1 ∨ v = t.2.1 ∨ v = t.2.2) :
    (v, triOutAt t v) ∈ triDirEdges t ∧
    (triInAt t v, v) ∈ triDirEdges t ∧
    (∀ r : Fin n, (v, r) ∈ triDirEdges t ↔ r = triOutAt t v) ∧
    (∀ r : Fin n, (r, v) ∈ triDirEdges t ↔ r = triInAt t v) ∧
    0 < det3 (p v) (p (triOutAt t v)) (p (triInAt t v)) ∧
    triAngleAt p t v = hAngle (p v) (p (triOutAt t v)) (p (triInAt t v)) := by
  obtain ⟨h12, h13, h23⟩ := tri_verts_ne ht
  have hcan := D.canon t ht
  have hdet0 : 0 < det3 (p t.1) (p t.2.1) (p t.2.2) := by
    have h := hcan.2.2
    rw [orient_klein (hp t.1) (hp t.2.1) (hp t.2.2)] at h
    exact (div_pos_iff_of_pos_right (mul_pos (mul_pos (hp t.1).1 (hp t.2.1).1) (hp t.2.2).1)).mp h
  rcases t with ⟨a, b, c⟩
  dsimp only at h12 h13 h23 hdet0 hv ⊢
  rcases hv with rfl | rfl | rfl
  · refine ⟨by simp [triOutAt, triDirEdges], by simp [triInAt, triDirEdges],
      fun r => by simp [triOutAt, triDirEdges, h12, h13],
      fun r => by simp [triInAt, triDirEdges, h12, h13],
      by simpa [triOutAt, triInAt] using hdet0,
      by simp [triAngleAt, triOutAt, triInAt]⟩
  · refine ⟨by simp [triOutAt, triDirEdges, h12.symm], by simp [triInAt, triDirEdges, h12.symm],
      fun r => by simp [triOutAt, triDirEdges, h12.symm, h23],
      fun r => by simp [triInAt, triDirEdges, h12.symm, h23],
      by simp only [triOutAt, triInAt, h12.symm, ↓reduceIte]; rwa [← det3_cyc],
      by simp [triAngleAt, triOutAt, triInAt, h12.symm]⟩
  · refine ⟨by simp [triOutAt, triDirEdges, h13.symm, h23.symm],
      by simp [triInAt, triDirEdges, h13.symm, h23.symm],
      fun r => by simp [triOutAt, triDirEdges, h13.symm, h23.symm],
      fun r => by simp [triInAt, triDirEdges, h13.symm, h23.symm],
      by simp only [triOutAt, triInAt, h13.symm, h23.symm, ↓reduceIte]; rw [det3_cyc]; exact hdet0,
      by simp [triAngleAt, triOutAt, triInAt, h13.symm, h23.symm]⟩

lemma sum_triAngleAt {n : ℕ} (p : Fin n → Vec3) {D : ValidTri (fun i => klein (p i))}
    {t : Fin n × Fin n × Fin n} (ht : t ∈ D.tris) :
    ∑ v : Fin n, triAngleAt p t v =
      hAngle (p t.1) (p t.2.1) (p t.2.2) +
      hAngle (p t.2.1) (p t.2.2) (p t.1) +
      hAngle (p t.2.2) (p t.1) (p t.2.1) := by
  obtain ⟨h12, h13, h23⟩ := tri_verts_ne ht
  let S : Finset (Fin n) := {t.1, t.2.1, t.2.2}
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
    simp only [triAngleAt, ↓reduceIte, h12.symm, h13.symm, h23.symm]
    ring
  · intro v _ hv
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    simp [triAngleAt, hv.1, hv.2.1, hv.2.2]


set_option maxHeartbeats 1600000 in
/-- Interior vertex star angle identity: every interior vertex has incident Tin triangle angle sum 2*pi. -/
lemma vertex_star_angles {n : ℕ} {d : ℝ} {p : Fin n → Vec3}
    (hp : ∀ i, isHPoint (p i))
    (h2 : twoConn p d) (D : ValidTri (fun i => klein (p i)))
    (hG_sub : edgesG p d ⊆ edgesOf D.tris) :
    let Tin := TinTris D.tris (edgesG p d)
    let Bdir := hullDirEdges Tin
    let Vbd := Bdir.image Prod.fst
    (∀ v : Fin n, v ∉ Vbd → ∑ t ∈ Tin, triAngleAt p t v = 2 * π) ∧
    (∀ v : Fin n, v ∈ Vbd →
      ∃ u w : Fin n,
        (u, v) ∈ Bdir ∧ (v, w) ∈ Bdir ∧
        (∀ r : Fin n, (r, v) ∈ Bdir ↔ r = u) ∧
        (∀ r : Fin n, (v, r) ∈ Bdir ↔ r = w) ∧
        0 < ∑ t ∈ Tin, triAngleAt p t v ∧
        ∑ t ∈ Tin, triAngleAt p t v ≤ 2 * π ∧
        hDir (p v) (p u) / (‖hDir (p v) (p u)‖ : ℂ) =
          Complex.exp (↑(∑ t ∈ Tin, triAngleAt p t v) * Complex.I) *
            (hDir (p v) (p w) / (‖hDir (p v) (p w)‖ : ℂ))) := by
  classical
  intro Tin Bdir Vbd
  let Q : Fin n → ℝ × ℝ := fun i => klein (p i)
  let EG := edgesG p d
  let Ein := edgesOf Tin
  obtain ⟨hTin_sub, _, _, hEG_sub_Ein, hBdir_out_le1, hBdir_bal, _, _, _, _, _, _⟩ :=
    Tin_properties h2 D hG_sub
  have hv_both : ∀ v : Fin n,
      (v ∉ Vbd → ∑ t ∈ Tin, triAngleAt p t v = 2 * π) ∧
      (v ∈ Vbd →
        ∃ u w : Fin n,
          (u, v) ∈ Bdir ∧ (v, w) ∈ Bdir ∧
          (∀ r : Fin n, (r, v) ∈ Bdir ↔ r = u) ∧
          (∀ r : Fin n, (v, r) ∈ Bdir ↔ r = w) ∧
          0 < ∑ t ∈ Tin, triAngleAt p t v ∧
          ∑ t ∈ Tin, triAngleAt p t v ≤ 2 * π ∧
          hDir (p v) (p u) / (‖hDir (p v) (p u)‖ : ℂ) =
            Complex.exp (↑(∑ t ∈ Tin, triAngleAt p t v) * Complex.I) *
              (hDir (p v) (p w) / (‖hDir (p v) (p w)‖ : ℂ))) := by
    intro v
    let Tv : Finset (Fin n × Fin n × Fin n) := Tin.filter (fun t => v = t.1 ∨ v = t.2.1 ∨ v = t.2.2)
    have hsum_Tv : ∑ t ∈ Tin, triAngleAt p t v = ∑ t ∈ Tv, triAngleAt p t v := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun t ht hnt => ?_
      simp only [Tv, Finset.mem_filter, ht, true_and, not_or] at hnt
      simp [triAngleAt, hnt.1, hnt.2.1, hnt.2.2]
    have hTv_star : ∀ t ∈ Tv,
        (v, triOutAt t v) ∈ triDirEdges t ∧
        (triInAt t v, v) ∈ triDirEdges t ∧
        0 < det3 (p v) (p (triOutAt t v)) (p (triInAt t v)) ∧
        triAngleAt p t v = hAngle (p v) (p (triOutAt t v)) (p (triInAt t v)) := fun t ht => by
      have h := tri_star_basic hp (hTin_sub (Finset.mem_filter.mp ht).1) (Finset.mem_filter.mp ht).2
      exact ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
    -- 1. Open angular sectors of distinct triangles in Tv are disjoint, so ∑_{t ∈ Tv} θ_t ≤ 2*π
    let Iof : ℝ → ℝ → Set ℝ := fun φ θ =>
      if φ + θ ≤ π then Ioo φ (φ + θ)
      else Ioo φ π ∪ Ioo (-π) (φ + θ - 2 * π)
    let sector : (Fin n × Fin n × Fin n) → Set ℝ := fun t =>
      Iof (hDir (p v) (p (triOutAt t v))).arg (triAngleAt p t v)
    have hray_in_open : ∀ t ∈ Tv, ∀ α ∈ sector t,
        ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 →
          let Y := boost (invVec3 (p v)) ⟨ε * cos α, ε * sin α, 1⟩
          0 < Y.t ∧ klein Y ∈ triOpen Q t := by
      intro t ht α hα
      have hst := hTv_star t ht
      have hang := hAngle_of_det3_pos (hp v) (hp (triOutAt t v)) (hp (triInAt t v)) hst.2.2.1
      set z1 := hDir (p v) (p (triOutAt t v))
      set z2 := hDir (p v) (p (triInAt t v))
      set φ := z1.arg
      set θ := triAngleAt p t v
      have hθ_eq : θ = (z2 / z1).arg := by rw [hst.2.2.2]; exact hang.2.2.2.2.2.1
      have hθ_pos : 0 < θ := by rw [hst.2.2.2]; exact hang.2.2.2.1
      have hθ_lt : θ < π := by rw [hst.2.2.2]; exact hang.2.2.2.2.1
      have hsin1 : 0 < sin (α - φ) := by
        dsimp [sector, Iof] at hα
        split_ifs at hα with hle
        · exact sin_pos_of_pos_of_lt_pi (by linarith [hα.1]) (by linarith [hα.2, hθ_lt])
        · rcases hα with hα | hα
          · exact sin_pos_of_pos_of_lt_pi (by linarith [hα.1]) (by linarith [hα.2, hle, hθ_lt, Complex.neg_pi_lt_arg z1])
          · rw [← sin_add_two_pi (α - φ)]
            exact sin_pos_of_pos_of_lt_pi (by linarith [hα.1, Complex.arg_le_pi z1]) (by linarith [hα.2, hθ_lt])
      have hsin2 : 0 < sin (φ + θ - α) := by
        dsimp [sector, Iof] at hα
        split_ifs at hα with hle
        · exact sin_pos_of_pos_of_lt_pi (by linarith [hα.2]) (by linarith [hα.1, hθ_lt])
        · rcases hα with hα | hα
          · exact sin_pos_of_pos_of_lt_pi (by linarith [hα.2, hle]) (by linarith [hα.1, hθ_lt])
          · rw [← sin_sub_two_pi (φ + θ - α)]
            exact sin_pos_of_pos_of_lt_pi (by linarith [hα.2]) (by linarith [hα.1, Complex.arg_le_pi z1, hθ_lt])
      have hz1_re : z1.re = ‖z1‖ * cos φ := by
        have h := congrArg Complex.re (Complex.norm_mul_exp_arg_mul_I z1)
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero] at h
        exact h.symm
      have hz1_im : z1.im = ‖z1‖ * sin φ := by
        have h := congrArg Complex.im (Complex.norm_mul_exp_arg_mul_I z1)
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, add_zero] at h
        exact h.symm
      have hz2_polar : z2 = (‖z2‖ : ℂ) * Complex.exp (↑(φ + θ) * Complex.I) := by
        have h1 := hang.2.2.2.2.2.2
        rw [← hst.2.2.2] at h1
        have h2 : z1 / (‖z1‖ : ℂ) = Complex.exp (↑φ * Complex.I) := by
          have hp1 := Complex.norm_mul_exp_arg_mul_I z1
          have hn1 : (‖z1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hang.1)
          field_simp [hn1]; linear_combination hp1.symm
        rw [h2] at h1
        change z2 / (‖z2‖ : ℂ) = Complex.exp (↑θ * Complex.I) * Complex.exp (↑φ * Complex.I) at h1
        have hn2 : (‖z2‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hang.2.1)
        have h3 : z2 = (‖z2‖ : ℂ) * (Complex.exp (↑θ * Complex.I) * Complex.exp (↑φ * Complex.I)) := by
          have h1' := congrArg (fun w => (‖z2‖ : ℂ) * w) h1
          rw [mul_div_cancel₀ _ hn2] at h1'
          exact h1'
        have hexp_arg : ↑θ * Complex.I + ↑φ * Complex.I = ↑(φ + θ) * Complex.I := by
          rw [Complex.ofReal_add]; ring
        exact h3.trans (by rw [← Complex.exp_add, hexp_arg])
      have hz2_re : z2.re = ‖z2‖ * cos (φ + θ) := by
        have h := congrArg Complex.re hz2_polar
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero] at h
        exact h
      have hz2_im : z2.im = ‖z2‖ * sin (φ + θ) := by
        have h := congrArg Complex.im hz2_polar
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, add_zero] at h
        exact h
      have hc1_pos : 0 < z1.re * sin α - z1.im * cos α := by
        rw [hz1_re, hz1_im]
        have : ‖z1‖ * cos φ * sin α - ‖z1‖ * sin φ * cos α = ‖z1‖ * sin (α - φ) := by
          rw [sin_sub]; ring
        rw [this]; exact mul_pos (norm_pos_iff.mpr hang.1) hsin1
      have hc2_pos : 0 < cos α * z2.im - sin α * z2.re := by
        rw [hz2_re, hz2_im]
        have : cos α * (‖z2‖ * sin (φ + θ)) - sin α * (‖z2‖ * cos (φ + θ)) = ‖z2‖ * sin (φ + θ - α) := by
          rw [sin_sub]; ring
        rw [this]; exact mul_pos (norm_pos_iff.mpr hang.2.1) hsin2
      let b1 := boost (p v) (p (triOutAt t v))
      let b2 := boost (p v) (p (triInAt t v))
      let M1 : ℝ := |(p v).x * cos α + (p v).y * sin α| + 1
      let C3 : ℝ := b1.x * (b2.t * sin α) - b1.y * (b2.t * cos α) -
        b2.x * (b1.t * sin α) + b2.y * (b1.t * cos α)
      let M2 : ℝ := |C3| + 1
      let ε0 : ℝ := min ((p v).t / M1) (det3 (p v) (p (triOutAt t v)) (p (triInAt t v)) / M2)
      have hM1 : 0 < M1 := by dsimp [M1]; positivity
      have hM2 : 0 < M2 := by dsimp [M2]; positivity
      refine ⟨ε0, lt_min (div_pos (hp v).1 hM1) (div_pos hst.2.2.1 hM2), fun ε hε0 hεlt => ?_⟩
      intro Y
      have hYt : 0 < Y.t := by
        have hY_eq : Y.t = (p v).t + ε * ((p v).x * cos α + (p v).y * sin α) := by
          dsimp [Y, boost, invVec3]; ring
        rw [hY_eq]
        have h1 : ε * M1 < (p v).t := (lt_div_iff₀ hM1).mp (lt_of_lt_of_le hεlt (min_le_left _ _))
        have h2 : -((p v).x * cos α + (p v).y * sin α) ≤ M1 := by
          dsimp [M1]; linarith [neg_le_abs ((p v).x * cos α + (p v).y * sin α)]
        nlinarith
      refine ⟨hYt, ?_⟩
      have hbY : boost (p v) Y = ⟨ε * cos α, ε * sin α, 1⟩ := boost_inv_right (hp v)
      have hd1 : 0 < det3 (p v) (p (triOutAt t v)) Y := by
        rw [← det3_boost (hp v), boost_self (hp v), hbY]
        have : det3 ⟨0, 0, 1⟩ b1 ⟨ε * cos α, ε * sin α, 1⟩ = ε * (z1.re * sin α - z1.im * cos α) := by
          dsimp [det3, z1, hDir, b1]; ring
        change 0 < det3 ⟨0, 0, 1⟩ b1 ⟨ε * cos α, ε * sin α, 1⟩
        rw [this]; exact mul_pos hε0 hc1_pos
      have hd2 : 0 < det3 (p (triInAt t v)) (p v) Y := by
        rw [← det3_boost (hp v), boost_self (hp v), hbY]
        have : det3 b2 ⟨0, 0, 1⟩ ⟨ε * cos α, ε * sin α, 1⟩ = ε * (cos α * z2.im - sin α * z2.re) := by
          dsimp [det3, z2, hDir, b2]; ring
        change 0 < det3 b2 ⟨0, 0, 1⟩ ⟨ε * cos α, ε * sin α, 1⟩
        rw [this]; exact mul_pos hε0 hc2_pos
      have hd3 : 0 < det3 (p (triOutAt t v)) (p (triInAt t v)) Y := by
        rw [← det3_boost (hp v), hbY]
        have hdet_eq : det3 b1 b2 ⟨ε * cos α, ε * sin α, 1⟩ =
            det3 (p v) (p (triOutAt t v)) (p (triInAt t v)) - ε * C3 := by
          have h0 : det3 (p v) (p (triOutAt t v)) (p (triInAt t v)) = det3 ⟨0, 0, 1⟩ b1 b2 := by
            rw [← det3_boost (hp v), boost_self (hp v)]
          rw [h0]; dsimp [det3, C3]; ring
        change 0 < det3 b1 b2 ⟨ε * cos α, ε * sin α, 1⟩
        rw [hdet_eq]
        have h1 : ε * M2 < det3 (p v) (p (triOutAt t v)) (p (triInAt t v)) :=
          (lt_div_iff₀ hM2).mp (lt_of_lt_of_le hεlt (min_le_right _ _))
        have h2 : C3 ≤ M2 := by dsimp [M2]; linarith [le_abs_self C3]
        nlinarith
      rw [triOpen_iff_edges]
      have hor_pos : ∀ a b : Fin n, 0 < det3 (p a) (p b) Y → 0 < orient (Q a) (Q b) (klein Y) := fun a b hdab => by
        dsimp [Q]; rw [orient_klein_tpos (hp a).1 (hp b).1 hYt]
        exact div_pos hdab (mul_pos (mul_pos (hp a).1 (hp b).1) hYt)
      obtain ⟨h12, h13, h23⟩ := tri_verts_ne (hTin_sub (Finset.mem_filter.mp ht).1)
      rcases (Finset.mem_filter.mp ht).2 with rfl | rfl | rfl
      · simp only [triOutAt, triInAt, ↓reduceIte] at hd1 hd2 hd3
        exact ⟨hor_pos _ _ hd1, hor_pos _ _ hd3, hor_pos _ _ hd2⟩
      · simp only [triOutAt, triInAt, h12.symm, ↓reduceIte] at hd1 hd2 hd3
        exact ⟨hor_pos _ _ hd2, hor_pos _ _ hd1, hor_pos _ _ hd3⟩
      · simp only [triOutAt, triInAt, h13.symm, h23.symm, ↓reduceIte] at hd1 hd2 hd3
        exact ⟨hor_pos _ _ hd3, hor_pos _ _ hd2, hor_pos _ _ hd1⟩
    have hsum_le_2pi : ∑ t ∈ Tv, triAngleAt p t v ≤ 2 * π := by
      have hdisj : Set.PairwiseDisjoint (Tv : Set (Fin n × Fin n × Fin n)) sector := by
        intro t1 ht1 t2 ht2 hne
        rw [Function.onFun, Set.disjoint_left]
        intro α h1 h2
        obtain ⟨ε1, hε1, hopen1⟩ := hray_in_open t1 ht1 α h1
        obtain ⟨ε2, hε2, hopen2⟩ := hray_in_open t2 ht2 α h2
        let ε := min ε1 ε2 / 2
        have hε_pos : 0 < ε := by positivity
        have hε_lt1 : ε < ε1 := by dsimp [ε]; linarith [min_le_left ε1 ε2]
        have hε_lt2 : ε < ε2 := by dsimp [ε]; linarith [min_le_right ε1 ε2]
        have ho1 := (hopen1 ε hε_pos hε_lt1).2
        have ho2 := (hopen2 ε hε_pos hε_lt2).2
        exact Set.disjoint_left.mp (D.disjoint_open t1 (hTin_sub (Finset.mem_filter.mp ht1).1)
          t2 (hTin_sub (Finset.mem_filter.mp ht2).1) hne) ho1 ho2
      have hmeas : ∀ t ∈ Tv, MeasurableSet (sector t) := fun t _ => by
        dsimp [sector, Iof]; split_ifs
        · exact measurableSet_Ioo
        · exact measurableSet_Ioo.union measurableSet_Ioo
      have hsub : (⋃ t ∈ Tv, sector t) ⊆ Ioo (-π) π := by
        refine Set.iUnion₂_subset fun t ht => ?_
        have hst := hTv_star t ht
        have hang := hAngle_of_det3_pos (hp v) (hp (triOutAt t v)) (hp (triInAt t v)) hst.2.2.1
        have hθ_lt : triAngleAt p t v < π := by rw [hst.2.2.2]; exact hang.2.2.2.2.1
        have hφ_gt := Complex.neg_pi_lt_arg (hDir (p v) (p (triOutAt t v)))
        have hφ_le := Complex.arg_le_pi (hDir (p v) (p (triOutAt t v)))
        dsimp [sector, Iof]; split_ifs with hle
        · intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
        · intro x hx; rcases hx with hx | hx
          · exact ⟨by linarith [hx.1], hx.2⟩
          · exact ⟨hx.1, by linarith [hx.2, pi_pos]⟩
      have hvol : ∀ t ∈ Tv, MeasureTheory.volume (sector t) = ENNReal.ofReal (triAngleAt p t v) := fun t ht => by
        have hst := hTv_star t ht
        have hang := hAngle_of_det3_pos (hp v) (hp (triOutAt t v)) (hp (triInAt t v)) hst.2.2.1
        have hθ_lt : triAngleAt p t v < π := by rw [hst.2.2.2]; exact hang.2.2.2.2.1
        have hφ_le := Complex.arg_le_pi (hDir (p v) (p (triOutAt t v)))
        dsimp [sector, Iof]; split_ifs with hle
        · rw [Real.volume_Ioo]; congr 1; ring
        · push Not at hle
          have hd_sub : Disjoint (Ioo (hDir (p v) (p (triOutAt t v))).arg π)
              (Ioo (-π) ((hDir (p v) (p (triOutAt t v))).arg + triAngleAt p t v - 2 * π)) := by
            rw [Set.disjoint_left]; intro x h1 h2; linarith [h1.1, h2.2, hθ_lt, pi_pos]
          rw [MeasureTheory.measure_union hd_sub measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo,
            ← ENNReal.ofReal_add (by linarith) (by linarith)]
          congr 1; ring
      have hle_vol : ENNReal.ofReal (∑ t ∈ Tv, triAngleAt p t v) ≤ ENNReal.ofReal (2 * π) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun t ht => by
          have hst := hTv_star t ht; rw [hst.2.2.2]; exact hAngle_nonneg _ _ _)]
        calc ∑ t ∈ Tv, ENNReal.ofReal (triAngleAt p t v)
            = ∑ t ∈ Tv, MeasureTheory.volume (sector t) :=
              Finset.sum_congr rfl fun t ht => (hvol t ht).symm
          _ = MeasureTheory.volume (⋃ t ∈ Tv, sector t) :=
              (MeasureTheory.measure_biUnion_finset hdisj hmeas).symm
          _ ≤ MeasureTheory.volume (Ioo (-π) π) := MeasureTheory.measure_mono hsub
          _ = ENNReal.ofReal (2 * π) := by rw [Real.volume_Ioo]; congr 1; ring
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_vol
    -- Helper: any nonempty balanced subset S ⊆ Tv (same out-rays and in-rays) has ∑ θ ≥ 2*π
    have hbalanced_ge_2pi : ∀ S : Finset (Fin n × Fin n × Fin n), S ⊆ Tv → S.Nonempty →
        S.image (fun t => triOutAt t v) = S.image (fun t => triInAt t v) →
        2 * π ≤ ∑ t ∈ S, triAngleAt p t v := by
      intro S hS hSne hbal
      let uvec : Fin n → ℂ := fun r => hDir (p v) (p r) / (‖hDir (p v) (p r)‖ : ℂ)
      have hinj_out : Set.InjOn (fun t => triOutAt t v) (S : Set (Fin n × Fin n × Fin n)) := fun t1 ht1 t2 ht2 heq => by
        dsimp only at heq
        exact D.edge_unique (v, triOutAt t1 v) t1 (hTin_sub (Finset.mem_filter.mp (hS ht1)).1)
          t2 (hTin_sub (Finset.mem_filter.mp (hS ht2)).1)
          (hTv_star t1 (hS ht1)).1 (heq ▸ (hTv_star t2 (hS ht2)).1)
      have hinj_in : Set.InjOn (fun t => triInAt t v) (S : Set (Fin n × Fin n × Fin n)) := fun t1 ht1 t2 ht2 heq => by
        dsimp only at heq
        exact D.edge_unique (triInAt t1 v, v) t1 (hTin_sub (Finset.mem_filter.mp (hS ht1)).1)
          t2 (hTin_sub (Finset.mem_filter.mp (hS ht2)).1)
          (hTv_star t1 (hS ht1)).2.1 (heq ▸ (hTv_star t2 (hS ht2)).2.1)
      have hprod_eq : ∏ t ∈ S, uvec (triInAt t v) = ∏ t ∈ S, uvec (triOutAt t v) := by
        rw [← Finset.prod_image hinj_in, ← Finset.prod_image hinj_out, hbal]
      have hstep_exp : ∀ t ∈ S, uvec (triInAt t v) =
          Complex.exp (↑(triAngleAt p t v) * Complex.I) * uvec (triOutAt t v) := fun t ht => by
        have hst := hTv_star t (hS ht)
        have hang := hAngle_of_det3_pos (hp v) (hp (triOutAt t v)) (hp (triInAt t v)) hst.2.2.1
        dsimp [uvec]; rw [hst.2.2.2]; exact hang.2.2.2.2.2.2
      have hprod_exp : ∏ t ∈ S, uvec (triInAt t v) =
          Complex.exp (↑(∑ t ∈ S, triAngleAt p t v) * Complex.I) * ∏ t ∈ S, uvec (triOutAt t v) := by
        rw [Finset.prod_congr rfl hstep_exp, Finset.prod_mul_distrib, ← Complex.exp_sum]
        congr 2; push_cast; rw [Finset.sum_mul]
      have hprod_ne : ∏ t ∈ S, uvec (triOutAt t v) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun t ht => ?_
        have hst := hTv_star t (hS ht)
        have hang := hAngle_of_det3_pos (hp v) (hp (triOutAt t v)) (hp (triInAt t v)) hst.2.2.1
        exact div_ne_zero hang.1 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hang.1))
      have hexp1 : Complex.exp (↑(∑ t ∈ S, triAngleAt p t v) * Complex.I) = 1 := by
        have h := hprod_exp.symm.trans hprod_eq
        exact mul_right_cancel₀ hprod_ne (by simpa using h)
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp1
      have hreal : ∑ t ∈ S, triAngleAt p t v = (k : ℝ) * (2 * π) := by
        have h1 : (↑(∑ t ∈ S, triAngleAt p t v) : ℂ) = ↑((k : ℝ) * (2 * π)) := by
          apply mul_right_cancel₀ Complex.I_ne_zero
          simpa [mul_assoc, mul_comm, mul_left_comm] using hk
        exact Complex.ofReal_injective h1
      have hpos : 0 < ∑ t ∈ S, triAngleAt p t v := by
        obtain ⟨t0, ht0⟩ := hSne
        have hst0 := hTv_star t0 (hS ht0)
        have h0pos : 0 < triAngleAt p t0 v := by
          rw [hst0.2.2.2]; exact (hAngle_of_det3_pos (hp v) (hp (triOutAt t0 v)) (hp (triInAt t0 v)) hst0.2.2.1).2.2.2.1
        exact lt_of_lt_of_le h0pos (Finset.single_le_sum (f := fun t => triAngleAt p t v) (fun t ht => by
          rw [(hTv_star t (hS ht)).2.2.2]; exact hAngle_nonneg _ _ _) ht0)
      have hk_pos : (0 : ℤ) < k := by
        by_contra hk0; push Not at hk0
        have hkR : (k : ℝ) ≤ 0 := Int.cast_nonpos.mpr hk0
        nlinarith [pi_pos, hreal, hpos]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
      nlinarith [pi_pos, hreal, hk1]
    refine ⟨?_, ?_⟩
    -- v ∉ Vbd ⇒ ∑ t ∈ Tin, triAngleAt p t v = 2 * π
    · intro hv_nVbd
      rw [hsum_Tv]
      have hno_out : ∀ r : Fin n, (v, r) ∉ Bdir := fun r hr =>
        hv_nVbd (Finset.mem_image.mpr ⟨(v, r), hr, rfl⟩)
      have hno_in : ∀ r : Fin n, (r, v) ∉ Bdir := fun r hr => by
        have h0 : (Bdir.filter (fun e => e.1 = v)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro e he hev; exact hno_out e.2 ((Prod.ext hev.symm rfl : (v, e.2) = e) ▸ he)
        have hbal : (Bdir.filter (fun e => e.2 = v)).card = (Bdir.filter (fun e => e.1 = v)).card := hBdir_bal v
        rw [h0] at hbal
        have hpos : 0 < (Bdir.filter (fun e => e.2 = v)).card :=
          Finset.card_pos.mpr ⟨(r, v), Finset.mem_filter.mpr ⟨hr, rfl⟩⟩
        omega
      have hTv_ne : Tv.Nonempty := by
        have hn : 3 ≤ n := h2.1
        obtain ⟨u, huv⟩ : ∃ u : Fin n, u ≠ v := by
          by_cases h0 : v = ⟨0, by omega⟩
          · exact ⟨⟨1, by omega⟩, by rw [h0]; intro h; have h1 := congrArg Fin.val h; dsimp only at h1; omega⟩
          · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
        obtain ⟨w, hwu, hwv⟩ : ∃ w : Fin n, w ≠ u ∧ w ≠ v := by
          have hcard : (Finset.univ.erase u |>.erase v).card ≥ 1 := by
            have h1 := Finset.card_erase_add_one (Finset.mem_univ u)
            have h2' : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
            have h3 := Finset.card_erase_add_one h2'
            simp only [Finset.card_univ, Fintype.card_fin] at h1; omega
          obtain ⟨w, hw⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hcard)
          obtain ⟨hwv', hw'⟩ := Finset.mem_erase.mp hw
          exact ⟨w, (Finset.mem_erase.mp hw').1, hwv'⟩
        have hwalk := h2.2 w v u hwv.symm hwu.symm
        rcases Relation.ReflTransGen.cases_head hwalk with hvu | ⟨b, hstep, _⟩
        · exact (huv hvu.symm).elim
        · have hmem : mkEdge v b ∈ Ein := hEG_sub_Ein (mkEdge_mem_edgesG.mpr hstep.2.2)
          obtain ⟨t, ht, het⟩ := Finset.mem_biUnion.mp hmem
          refine ⟨t, Finset.mem_filter.mpr ⟨ht, ?_⟩⟩
          dsimp [triEdges] at het; simp only [Finset.mem_insert, Finset.mem_singleton] at het
          rcases het with h | h | h <;> rw [mkEdge_eq_iff] at h <;> rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> tauto
      have hbal_Tv : Tv.image (fun t => triOutAt t v) = Tv.image (fun t => triInAt t v) := by
        ext r; simp only [Finset.mem_image]; constructor
        · rintro ⟨t, ht, rfl⟩
          have hdir : (v, triOutAt t v) ∈ dirEdgesOf Tin :=
            Finset.mem_biUnion.mpr ⟨t, (Finset.mem_filter.mp ht).1, (hTv_star t ht).1⟩
          have hopp : (triOutAt t v, v) ∈ dirEdgesOf Tin := by
            by_contra hnot; exact hno_out (triOutAt t v) (Finset.mem_filter.mpr ⟨hdir, hnot⟩)
          obtain ⟨t', ht', hdt'⟩ := Finset.mem_biUnion.mp hopp
          have hv' : v = t'.1 ∨ v = t'.2.1 ∨ v = t'.2.2 := by
            dsimp [triDirEdges] at hdt'; simp only [Finset.mem_insert, Finset.mem_singleton] at hdt'
            rcases hdt' with h | h | h <;> [exact Or.inr (Or.inl (Prod.mk.inj h).2);
              exact Or.inr (Or.inr (Prod.mk.inj h).2); exact Or.inl (Prod.mk.inj h).2]
          have ht'_Tv : t' ∈ Tv := Finset.mem_filter.mpr ⟨ht', hv'⟩
          exact ⟨t', ht'_Tv, ((tri_star_basic hp (hTin_sub ht') hv').2.2.2.1 _).mp hdt' |>.symm⟩
        · rintro ⟨t, ht, rfl⟩
          have hdir : (triInAt t v, v) ∈ dirEdgesOf Tin :=
            Finset.mem_biUnion.mpr ⟨t, (Finset.mem_filter.mp ht).1, (hTv_star t ht).2.1⟩
          have hopp : (v, triInAt t v) ∈ dirEdgesOf Tin := by
            by_contra hnot; exact hno_in (triInAt t v) (Finset.mem_filter.mpr ⟨hdir, hnot⟩)
          obtain ⟨t', ht', hdt'⟩ := Finset.mem_biUnion.mp hopp
          have hv' : v = t'.1 ∨ v = t'.2.1 ∨ v = t'.2.2 := by
            dsimp [triDirEdges] at hdt'; simp only [Finset.mem_insert, Finset.mem_singleton] at hdt'
            rcases hdt' with h | h | h <;> [exact Or.inl (Prod.mk.inj h).1;
              exact Or.inr (Or.inl (Prod.mk.inj h).1); exact Or.inr (Or.inr (Prod.mk.inj h).1)]
          have ht'_Tv : t' ∈ Tv := Finset.mem_filter.mpr ⟨ht', hv'⟩
          exact ⟨t', ht'_Tv, ((tri_star_basic hp (hTin_sub ht') hv').2.2.1 _).mp hdt' |>.symm⟩
      exact le_antisymm hsum_le_2pi (hbalanced_ge_2pi Tv (Finset.Subset.refl _) hTv_ne hbal_Tv)
    · intro hv_Vbd
      obtain ⟨e_out, he_out, he_out1⟩ := Finset.mem_image.mp hv_Vbd
      set w := e_out.2
      have hvw_B : (v, w) ∈ Bdir := by
        have : (v, w) = e_out := Prod.ext he_out1.symm rfl
        rwa [this]
      have hw_uniq : ∀ r : Fin n, (v, r) ∈ Bdir ↔ r = w := fun r => by
        constructor
        · intro hr
          have heq := Finset.card_le_one.mp (hBdir_out_le1 v)
            (v, r) (Finset.mem_filter.mpr ⟨hr, rfl⟩) (v, w) (Finset.mem_filter.mpr ⟨hvw_B, rfl⟩)
          exact (Prod.mk.inj heq).2
        · rintro rfl; exact hvw_B
      have hin_card : (Bdir.filter (fun e => e.2 = v)).card = 1 := by
        have hbalv : (Bdir.filter (fun e => e.2 = v)).card = (Bdir.filter (fun e => e.1 = v)).card := hBdir_bal v
        have hpos : 0 < (Bdir.filter (fun e => e.1 = v)).card :=
          Finset.card_pos.mpr ⟨(v, w), Finset.mem_filter.mpr ⟨hvw_B, rfl⟩⟩
        have hle1 : (Bdir.filter (fun e => e.1 = v)).card ≤ 1 := hBdir_out_le1 v
        omega
      obtain ⟨e_in, he_in_f⟩ := Finset.card_pos.mp (by omega : 0 < (Bdir.filter (fun e => e.2 = v)).card)
      obtain ⟨he_in, he_in2⟩ := Finset.mem_filter.mp he_in_f
      set u := e_in.1
      have huv_B : (u, v) ∈ Bdir := by
        have : (u, v) = e_in := Prod.ext rfl he_in2.symm
        rwa [this]
      have hu_uniq : ∀ r : Fin n, (r, v) ∈ Bdir ↔ r = u := fun r => by
        constructor
        · intro hr
          have heq := Finset.card_le_one.mp hin_card.le
            (r, v) (Finset.mem_filter.mpr ⟨hr, rfl⟩) (u, v) (Finset.mem_filter.mpr ⟨huv_B, rfl⟩)
          exact (Prod.mk.inj heq).1
        · rintro rfl; exact huv_B
      let OutRays := Tv.image (fun t => triOutAt t v)
      let InRays := Tv.image (fun t => triInAt t v)
      have hw_out : w ∈ OutRays := by
        obtain ⟨t, ht, hdt⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hvw_B).1
        have hv' : v = t.1 ∨ v = t.2.1 ∨ v = t.2.2 := by
          dsimp [triDirEdges] at hdt; simp only [Finset.mem_insert, Finset.mem_singleton] at hdt
          rcases hdt with h | h | h <;> [exact Or.inl (Prod.mk.inj h).1;
            exact Or.inr (Or.inl (Prod.mk.inj h).1); exact Or.inr (Or.inr (Prod.mk.inj h).1)]
        have ht_Tv : t ∈ Tv := Finset.mem_filter.mpr ⟨ht, hv'⟩
        exact Finset.mem_image.mpr ⟨t, ht_Tv, ((tri_star_basic hp (hTin_sub ht) hv').2.2.1 w).mp hdt |>.symm⟩
      have hu_in : u ∈ InRays := by
        obtain ⟨t, ht, hdt⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp huv_B).1
        have hv' : v = t.1 ∨ v = t.2.1 ∨ v = t.2.2 := by
          dsimp [triDirEdges] at hdt; simp only [Finset.mem_insert, Finset.mem_singleton] at hdt
          rcases hdt with h | h | h <;> [exact Or.inr (Or.inl (Prod.mk.inj h).2);
            exact Or.inr (Or.inr (Prod.mk.inj h).2); exact Or.inl (Prod.mk.inj h).2]
        have ht_Tv : t ∈ Tv := Finset.mem_filter.mpr ⟨ht, hv'⟩
        exact Finset.mem_image.mpr ⟨t, ht_Tv, ((tri_star_basic hp (hTin_sub ht) hv').2.2.2.1 u).mp hdt |>.symm⟩
      have hw_not_in : w ∉ InRays := by
        intro hmem; obtain ⟨t, ht, hr⟩ := Finset.mem_image.mp hmem
        have hdir : (w, v) ∈ dirEdgesOf Tin :=
          Finset.mem_biUnion.mpr ⟨t, (Finset.mem_filter.mp ht).1, hr ▸ (hTv_star t ht).2.1⟩
        exact (Finset.mem_filter.mp hvw_B).2 hdir
      have hu_not_out : u ∉ OutRays := by
        intro hmem; obtain ⟨t, ht, hr⟩ := Finset.mem_image.mp hmem
        have hdir : (v, u) ∈ dirEdgesOf Tin :=
          Finset.mem_biUnion.mpr ⟨t, (Finset.mem_filter.mp ht).1, hr ▸ (hTv_star t ht).1⟩
        exact (Finset.mem_filter.mp huv_B).2 hdir
      have herase_eq : InRays.erase u = OutRays.erase w := by
        ext r; simp only [Finset.mem_erase, InRays, OutRays, Finset.mem_image]
        constructor
        · rintro ⟨hru, t, ht, rfl⟩
          refine ⟨fun h => hw_not_in (h ▸ Finset.mem_image.mpr ⟨t, ht, rfl⟩), ?_⟩
          have hdir : (triInAt t v, v) ∈ dirEdgesOf Tin :=
            Finset.mem_biUnion.mpr ⟨t, (Finset.mem_filter.mp ht).1, (hTv_star t ht).2.1⟩
          have hopp : (v, triInAt t v) ∈ dirEdgesOf Tin := by
            by_contra hnot
            exact hru ((hu_uniq _).mp (Finset.mem_filter.mpr ⟨hdir, hnot⟩))
          obtain ⟨t', ht', hdt'⟩ := Finset.mem_biUnion.mp hopp
          have hv' : v = t'.1 ∨ v = t'.2.1 ∨ v = t'.2.2 := by
            dsimp [triDirEdges] at hdt'; simp only [Finset.mem_insert, Finset.mem_singleton] at hdt'
            rcases hdt' with h | h | h <;> [exact Or.inl (Prod.mk.inj h).1;
              exact Or.inr (Or.inl (Prod.mk.inj h).1); exact Or.inr (Or.inr (Prod.mk.inj h).1)]
          exact ⟨t', Finset.mem_filter.mpr ⟨ht', hv'⟩,
            ((tri_star_basic hp (hTin_sub ht') hv').2.2.1 _).mp hdt' |>.symm⟩
        · rintro ⟨hrw, t, ht, rfl⟩
          refine ⟨fun h => hu_not_out (h ▸ Finset.mem_image.mpr ⟨t, ht, rfl⟩), ?_⟩
          have hdir : (v, triOutAt t v) ∈ dirEdgesOf Tin :=
            Finset.mem_biUnion.mpr ⟨t, (Finset.mem_filter.mp ht).1, (hTv_star t ht).1⟩
          have hopp : (triOutAt t v, v) ∈ dirEdgesOf Tin := by
            by_contra hnot
            exact hrw ((hw_uniq _).mp (Finset.mem_filter.mpr ⟨hdir, hnot⟩))
          obtain ⟨t', ht', hdt'⟩ := Finset.mem_biUnion.mp hopp
          have hv' : v = t'.1 ∨ v = t'.2.1 ∨ v = t'.2.2 := by
            dsimp [triDirEdges] at hdt'; simp only [Finset.mem_insert, Finset.mem_singleton] at hdt'
            rcases hdt' with h | h | h <;> [exact Or.inr (Or.inl (Prod.mk.inj h).2);
              exact Or.inr (Or.inr (Prod.mk.inj h).2); exact Or.inl (Prod.mk.inj h).2]
          exact ⟨t', Finset.mem_filter.mpr ⟨ht', hv'⟩,
            ((tri_star_basic hp (hTin_sub ht') hv').2.2.2.1 _).mp hdt' |>.symm⟩
      let uvec : Fin n → ℂ := fun r => hDir (p v) (p r) / (‖hDir (p v) (p r)‖ : ℂ)
      have hinj_out : Set.InjOn (fun t => triOutAt t v) (Tv : Set (Fin n × Fin n × Fin n)) :=
        fun t1 ht1 t2 ht2 heq => by
          dsimp only at heq
          exact D.edge_unique (v, triOutAt t1 v) t1 (hTin_sub (Finset.mem_filter.mp ht1).1)
            t2 (hTin_sub (Finset.mem_filter.mp ht2).1) (hTv_star t1 ht1).1 (heq ▸ (hTv_star t2 ht2).1)
      have hinj_in : Set.InjOn (fun t => triInAt t v) (Tv : Set (Fin n × Fin n × Fin n)) :=
        fun t1 ht1 t2 ht2 heq => by
          dsimp only at heq
          exact D.edge_unique (triInAt t1 v, v) t1 (hTin_sub (Finset.mem_filter.mp ht1).1)
            t2 (hTin_sub (Finset.mem_filter.mp ht2).1) (hTv_star t1 ht1).2.1 (heq ▸ (hTv_star t2 ht2).2.1)
      have hstep_exp : ∀ t ∈ Tv, uvec (triInAt t v) =
          Complex.exp (↑(triAngleAt p t v) * Complex.I) * uvec (triOutAt t v) := fun t ht => by
        have hst := hTv_star t ht
        have hang := hAngle_of_det3_pos (hp v) (hp (triOutAt t v)) (hp (triInAt t v)) hst.2.2.1
        dsimp [uvec]; rw [hst.2.2.2]; exact hang.2.2.2.2.2.2
      have hprod_exp : ∏ t ∈ Tv, uvec (triInAt t v) =
          Complex.exp (↑(∑ t ∈ Tv, triAngleAt p t v) * Complex.I) * ∏ t ∈ Tv, uvec (triOutAt t v) := by
        rw [Finset.prod_congr rfl hstep_exp, Finset.prod_mul_distrib, ← Complex.exp_sum]
        congr 2; push_cast; rw [Finset.sum_mul]
      have hprod_in : ∏ t ∈ Tv, uvec (triInAt t v) = uvec u * ∏ r ∈ InRays.erase u, uvec r := by
        rw [← Finset.prod_image hinj_in]; exact (Finset.mul_prod_erase InRays uvec hu_in).symm
      have hprod_out : ∏ t ∈ Tv, uvec (triOutAt t v) = uvec w * ∏ r ∈ OutRays.erase w, uvec r := by
        rw [← Finset.prod_image hinj_out]; exact (Finset.mul_prod_erase OutRays uvec hw_out).symm
      have hprod_er_ne : ∏ r ∈ OutRays.erase w, uvec r ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun r hr => ?_
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hr)
        have hst := hTv_star t ht
        have hang := hAngle_of_det3_pos (hp v) (hp (triOutAt t v)) (hp (triInAt t v)) hst.2.2.1
        exact div_ne_zero hang.1 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hang.1))
      have hrot : uvec u = Complex.exp (↑(∑ t ∈ Tv, triAngleAt p t v) * Complex.I) * uvec w := by
        rw [hprod_in, hprod_out, herase_eq] at hprod_exp
        apply mul_right_cancel₀ hprod_er_ne
        calc uvec u * ∏ r ∈ OutRays.erase w, uvec r
            = Complex.exp (↑(∑ t ∈ Tv, triAngleAt p t v) * Complex.I) *
                (uvec w * ∏ r ∈ OutRays.erase w, uvec r) := hprod_exp
          _ = (Complex.exp (↑(∑ t ∈ Tv, triAngleAt p t v) * Complex.I) * uvec w) *
                ∏ r ∈ OutRays.erase w, uvec r := by ring
      have hpos : 0 < ∑ t ∈ Tv, triAngleAt p t v := by
        obtain ⟨t0, ht0, _⟩ := Finset.mem_image.mp hw_out
        have hst0 := hTv_star t0 ht0
        have h0pos : 0 < triAngleAt p t0 v := by
          rw [hst0.2.2.2]
          exact (hAngle_of_det3_pos (hp v) (hp (triOutAt t0 v)) (hp (triInAt t0 v)) hst0.2.2.1).2.2.2.1
        exact lt_of_lt_of_le h0pos (Finset.single_le_sum (f := fun t => triAngleAt p t v)
          (fun t ht => by rw [(hTv_star t ht).2.2.2]; exact hAngle_nonneg _ _ _) ht0)
      rw [hsum_Tv]
      exact ⟨u, w, huv_B, hvw_B, hu_uniq, hw_uniq, hpos, hsum_le_2pi, hrot⟩
  exact ⟨fun v hv => (hv_both v).1 hv, fun v hv => (hv_both v).2 hv⟩

/-- Signed half-angle psi associated with a directed edge e of triangle t. -/
noncomputable def triPsi {n : ℕ} (p : Fin n → Vec3) (t : Fin n × Fin n × Fin n) (e : Fin n × Fin n) : ℝ :=
  let A := hAngle (p t.1) (p t.2.1) (p t.2.2)
  let B := hAngle (p t.2.1) (p t.2.2) (p t.1)
  let C := hAngle (p t.2.2) (p t.1) (p t.2.1)
  if e = (t.1, t.2.1) then (A + B - C) / 2
  else if e = (t.2.1, t.2.2) then (B + C - A) / 2
  else if e = (t.2.2, t.1) then (C + A - B) / 2
  else 0

/-- Third vertex of triangle t opposite to directed edge e ∈ triDirEdges t. -/
def triOppVert {n : ℕ} (t : Fin n × Fin n × Fin n) (e : Fin n × Fin n) : Fin n :=
  if e = (t.1, t.2.1) then t.2.2
  else if e = (t.2.1, t.2.2) then t.1
  else t.2.1


/-! ## Module B: Exact Poincare-disk Stokes triangle area identity -/

noncomputable def toDisk (v : Vec3) (hv : isHPoint v) : Disk :=
  ⟨(v.x / (v.t + 1), v.y / (v.t + 1)), by
    have ht1 : 0 < v.t + 1 := by linarith [hv.1]
    rw [div_pow, div_pow, ← add_div, div_lt_one (sq_pos_of_pos ht1)]
    nlinarith [hv.1, hv.2]⟩

lemma fromDisk_toDisk {v : Vec3} (hv : isHPoint v) : fromDisk (toDisk v hv) = v := by
  have ht1 : v.t + 1 ≠ 0 := by linarith [hv.1]
  have hden : 1 - ((v.x / (v.t + 1)) ^ 2 + (v.y / (v.t + 1)) ^ 2) = 2 / (v.t + 1) := by
    field_simp [ht1]; linear_combination hv.2
  apply Vec3.ext
  · dsimp [fromDisk, toDisk]; rw [hden]; field_simp [ht1]
  · dsimp [fromDisk, toDisk]; rw [hden]; field_simp [ht1]
  · dsimp [fromDisk, toDisk]; rw [hden]; field_simp [ht1]; linear_combination -hv.2

noncomputable def diskEdgeArea (p q : Disk) : ℝ :=
  2 * arctan ((p.val.1 * q.val.2 - p.val.2 * q.val.1) / (1 - p.val.1 * q.val.1 - p.val.2 * q.val.2))

lemma diskEdgeArea_antisymm (p q : Disk) : diskEdgeArea q p = -diskEdgeArea p q := by
  dsimp [diskEdgeArea]
  have hnum : q.val.1 * p.val.2 - q.val.2 * p.val.1 = -(p.val.1 * q.val.2 - p.val.2 * q.val.1) := by ring
  have hden : 1 - q.val.1 * p.val.1 - q.val.2 * p.val.2 = 1 - p.val.1 * q.val.1 - p.val.2 * q.val.2 := by ring
  rw [hnum, hden, neg_div, arctan_neg]; ring

lemma diskEdgeArea_le_of_contact {a b : Vec3} (ha : isHPoint a) (hb : isHPoint b)
    {d : ℝ} (hd : 0 < d) (hm : mink a b = cosh d) :
    diskEdgeArea (toDisk a ha) (toDisk b hb) ≤ 2 * uVal d := by
  have h1 := (le_abs_self _).trans (OMA.R_arxiv_2512_24832_R1.disk_edge (toDisk a ha) (toDisk b hb))
  have hdist : hyperbolicDistance (toDisk a ha) (toDisk b hb) = d := by
    rw [hyperbolicDistance_fromDisk, fromDisk_toDisk ha, fromDisk_toDisk hb, hm, arcosh_cosh hd.le]
  rw [hdist] at h1
  exact h1

noncomputable def diskC (p : Disk) : ℂ := ⟨p.val.1, p.val.2⟩

lemma hDir_fromDisk (p q : Disk) :
    hDir (fromDisk p) (fromDisk q) =
      (((2 / ((1 - (p.val.1 ^ 2 + p.val.2 ^ 2)) * (1 - (q.val.1 ^ 2 + q.val.2 ^ 2)))) : ℝ) : ℂ) *
        ((diskC q - diskC p) * (1 - diskC p * starRingEnd ℂ (diskC q))) := by
  obtain ⟨⟨x, y⟩, hp⟩ := p; obtain ⟨⟨u, v⟩, hq⟩ := q
  change x ^ 2 + y ^ 2 < 1 at hp; change u ^ 2 + v ^ 2 < 1 at hq
  have h1 : 1 - (x ^ 2 + y ^ 2) ≠ 0 := by linarith
  have h2 : 1 - (u ^ 2 + v ^ 2) ≠ 0 := by linarith
  have h3 : (1 + (x ^ 2 + y ^ 2)) / (1 - (x ^ 2 + y ^ 2)) + 1 ≠ 0 := by
    have : 0 < (1 + (x ^ 2 + y ^ 2)) / (1 - (x ^ 2 + y ^ 2)) :=
      div_pos (by nlinarith [sq_nonneg x, sq_nonneg y]) (by linarith)
    linarith
  apply Complex.ext
  · simp only [hDir, boost, fromDisk, diskC, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.conj_re, Complex.conj_im, Complex.mul_im]
    field_simp [h1, h2, h3]; ring
  · simp only [hDir, boost, fromDisk, diskC, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.conj_re, Complex.conj_im, Complex.mul_re]
    field_simp [h1, h2, h3]; ring

lemma arg_eq_arctan_of_re_pos {w : ℂ} (hre : 0 < w.re) : w.arg = arctan (w.im / w.re) := by
  have hw_ne : w ≠ 0 := fun h => by rw [h] at hre; simp at hre
  have hn_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hcos_pos : 0 < cos w.arg := by rw [Complex.cos_arg hw_ne]; exact div_pos hre hn_pos
  have harg_gt : -(π / 2) < w.arg := by
    by_contra hle; push Not at hle
    have h1 : cos w.arg ≤ 0 := by
      have := cos_nonpos_of_pi_div_two_le_of_le (x := -w.arg) (by linarith) (by linarith [Complex.neg_pi_lt_arg w])
      rwa [cos_neg] at this
    linarith
  have harg_lt : w.arg < π / 2 := by
    by_contra hge; push Not at hge
    have h1 : cos w.arg ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [Complex.arg_le_pi w, pi_pos])
    linarith
  have htan : tan w.arg = w.im / w.re := by
    rw [tan_eq_sin_div_cos, Complex.sin_arg, Complex.cos_arg hw_ne]
    field_simp [hn_pos.ne', hre.ne']
  rw [← htan, arctan_tan harg_gt harg_lt]

lemma one_sub_diskC_mul_conj_exp (p q : Disk) :
    let w : ℂ := 1 - diskC p * starRingEnd ℂ (diskC q)
    0 < w.re ∧ w ≠ 0 ∧
    (starRingEnd ℂ w) / w = Complex.exp (↑(-diskEdgeArea p q) * Complex.I) ∧
    w = (‖w‖ : ℂ) * Complex.exp (↑(diskEdgeArea p q / 2) * Complex.I) := by
  intro w
  obtain ⟨⟨x, y⟩, hp⟩ := p; obtain ⟨⟨u, v⟩, hq⟩ := q
  change x ^ 2 + y ^ 2 < 1 at hp; change u ^ 2 + v ^ 2 < 1 at hq
  have hre : w.re = 1 - x * u - y * v := by simp [w, diskC]; ring
  have him : w.im = x * v - y * u := by simp [w, diskC]; ring
  have hre_pos : 0 < w.re := by rw [hre]; nlinarith [sq_nonneg (x - u), sq_nonneg (y - v)]
  have hw_ne : w ≠ 0 := fun h => by rw [h] at hre_pos; simp at hre_pos
  have harg : w.arg = arctan (w.im / w.re) := arg_eq_arctan_of_re_pos hre_pos
  have harea : diskEdgeArea ⟨(x, y), hp⟩ ⟨(u, v), hq⟩ = 2 * w.arg := by
    rw [harg, hre, him]; dsimp [diskEdgeArea]
  have hpolar : w = (‖w‖ : ℂ) * Complex.exp (↑w.arg * Complex.I) := (Complex.norm_mul_exp_arg_mul_I w).symm
  have hpolar2 : w = (‖w‖ : ℂ) * Complex.exp (↑(diskEdgeArea ⟨(x, y), hp⟩ ⟨(u, v), hq⟩ / 2) * Complex.I) := by
    rw [harea, mul_div_cancel_left₀ _ (by norm_num)]; exact hpolar
  have hconj : starRingEnd ℂ w = (‖w‖ : ℂ) * Complex.exp (↑(-w.arg) * Complex.I) := by
    conv_lhs => rw [hpolar]
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    simp [map_mul, Complex.conj_ofReal, Complex.conj_I]
  have hdiv : (starRingEnd ℂ w) / w = Complex.exp (↑(-diskEdgeArea ⟨(x, y), hp⟩ ⟨(u, v), hq⟩) * Complex.I) := by
    have hn : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw_ne)
    calc (starRingEnd ℂ w) / w
        = ((‖w‖ : ℂ) * Complex.exp (↑(-w.arg) * Complex.I)) /
            ((‖w‖ : ℂ) * Complex.exp (↑w.arg * Complex.I)) := by rw [hconj]; congr 1
      _ = Complex.exp (↑(-w.arg) * Complex.I) / Complex.exp (↑w.arg * Complex.I) :=
            mul_div_mul_left _ _ hn
      _ = Complex.exp (↑(-diskEdgeArea ⟨(x, y), hp⟩ ⟨(u, v), hq⟩) * Complex.I) := by
            rw [← Complex.exp_sub, harea]; congr 1; push_cast; ring
  exact ⟨hre_pos, hw_ne, hdiv, hpolar2⟩

lemma exp_tri_area_sub_diskEdges (p q r : Disk)
    (hdet : 0 < det3 (fromDisk p) (fromDisk q) (fromDisk r)) :
    Complex.exp (↑((π - (hAngle (fromDisk p) (fromDisk q) (fromDisk r) +
        hAngle (fromDisk q) (fromDisk r) (fromDisk p) +
        hAngle (fromDisk r) (fromDisk p) (fromDisk q))) -
      (diskEdgeArea p q + diskEdgeArea q r + diskEdgeArea r p)) * Complex.I) = 1 := by
  let a := fromDisk p; let b := fromDisk q; let c := fromDisk r
  have ha := isHPoint_fromDisk p; have hb := isHPoint_fromDisk q; have hc := isHPoint_fromDisk r
  have hdet1 : 0 < det3 a b c := hdet
  have hdet2 : 0 < det3 b c a := by rw [← det3_cyc]; exact hdet
  have hdet3 : 0 < det3 c a b := by rw [det3_cyc]; exact hdet
  have hA := hAngle_of_det3_pos ha hb hc hdet1
  have hB := hAngle_of_det3_pos hb hc ha hdet2
  have hC := hAngle_of_det3_pos hc ha hb hdet3
  have hab_ne : a ≠ b := fun h => by have h0 : det3 a b c = 0 := (by rw [h]; dsimp [det3]; ring); linarith
  have hbc_ne : b ≠ c := fun h => by have h0 : det3 a b c = 0 := (by rw [h]; dsimp [det3]; ring); linarith
  have hca_ne : c ≠ a := fun h => by have h0 : det3 a b c = 0 := (by rw [h]; dsimp [det3]; ring); linarith
  have hdiskC_inj : ∀ u v : Disk, diskC u = diskC v → u = v := fun u v h =>
    Subtype.ext (Prod.ext (by simpa [diskC] using congrArg Complex.re h)
      (by simpa [diskC] using congrArg Complex.im h))
  have hpq : diskC q - diskC p ≠ 0 := fun h => hab_ne (congrArg fromDisk (hdiskC_inj p q (sub_eq_zero.mp h).symm))
  have hqr : diskC r - diskC q ≠ 0 := fun h => hbc_ne (congrArg fromDisk (hdiskC_inj q r (sub_eq_zero.mp h).symm))
  have hrp : diskC p - diskC r ≠ 0 := fun h => hca_ne (congrArg fromDisk (hdiskC_inj r p (sub_eq_zero.mp h).symm))
  have h12 := one_sub_diskC_mul_conj_exp p q
  have h23 := one_sub_diskC_mul_conj_exp q r
  have h31 := one_sub_diskC_mul_conj_exp r p
  have hratio_form : ∀ (z1 z2 : ℂ) (θ : ℝ), z1 ≠ 0 → z2 ≠ 0 →
      z2 / (‖z2‖ : ℂ) = Complex.exp (↑θ * Complex.I) * (z1 / (‖z1‖ : ℂ)) →
      z2 / z1 = ((‖z2‖ / ‖z1‖ : ℝ) : ℂ) * Complex.exp (↑θ * Complex.I) := fun z1 z2 θ hz1 hz2 h => by
    have hn1 : (‖z1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz1)
    have hn2 : (‖z2‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz2)
    calc z2 / z1 = ((‖z2‖ / ‖z1‖ : ℝ) : ℂ) * ((z2 / (‖z2‖ : ℂ)) / (z1 / (‖z1‖ : ℂ))) := by
          push_cast; field_simp [hz1, hn1, hn2]
      _ = ((‖z2‖ / ‖z1‖ : ℝ) : ℂ) * Complex.exp (↑θ * Complex.I) := by
          rw [h, mul_div_cancel_right₀ _ (div_ne_zero hz1 hn1)]
  have hq1 := hratio_form _ _ _ hA.1 hA.2.1 hA.2.2.2.2.2.2
  have hq2 := hratio_form _ _ _ hB.1 hB.2.1 hB.2.2.2.2.2.2
  have hq3 := hratio_form _ _ _ hC.1 hC.2.1 hC.2.2.2.2.2.2
  have hnorm_sym : ∀ u v : Vec3, isHPoint u → isHPoint v → ‖hDir u v‖ = ‖hDir v u‖ := fun u v hu hv => by
    rw [Complex.norm_def, Complex.norm_def, hDir_normSq hu hv, hDir_normSq hv hu, mink_comm]
  have hprod_lhs : (hDir a c / hDir a b) * (hDir b a / hDir b c) * (hDir c b / hDir c a) =
      Complex.exp (↑(hAngle a b c + hAngle b c a + hAngle c a b) * Complex.I) := by
    rw [hq1, hq2, hq3]
    have hn12 : ‖hDir a b‖ = ‖hDir b a‖ := hnorm_sym a b ha hb
    have hn23 : ‖hDir b c‖ = ‖hDir c b‖ := hnorm_sym b c hb hc
    have hn31 : ‖hDir c a‖ = ‖hDir a c‖ := hnorm_sym c a hc ha
    have hne1 : ‖hDir b a‖ ≠ 0 := norm_ne_zero_iff.mpr hB.2.1
    have hne2 : ‖hDir c b‖ ≠ 0 := norm_ne_zero_iff.mpr hC.2.1
    have hne3 : ‖hDir a c‖ ≠ 0 := norm_ne_zero_iff.mpr hA.2.1
    have hreal1 : (‖hDir a c‖ / ‖hDir a b‖) * (‖hDir b a‖ / ‖hDir b c‖) * (‖hDir c b‖ / ‖hDir c a‖) = 1 := by
      rw [hn12, hn23, hn31]; field_simp [hne1, hne2, hne3]
    calc (((‖hDir a c‖ / ‖hDir a b‖ : ℝ) : ℂ) * Complex.exp (↑(hAngle a b c) * Complex.I)) *
          (((‖hDir b a‖ / ‖hDir b c‖ : ℝ) : ℂ) * Complex.exp (↑(hAngle b c a) * Complex.I)) *
          (((‖hDir c b‖ / ‖hDir c a‖ : ℝ) : ℂ) * Complex.exp (↑(hAngle c a b) * Complex.I))
        = ↑((‖hDir a c‖ / ‖hDir a b‖) * (‖hDir b a‖ / ‖hDir b c‖) * (‖hDir c b‖ / ‖hDir c a‖)) *
          (Complex.exp (↑(hAngle a b c) * Complex.I) * Complex.exp (↑(hAngle b c a) * Complex.I) *
           Complex.exp (↑(hAngle c a b) * Complex.I)) := by push_cast; ring
      _ = Complex.exp (↑(hAngle a b c + hAngle b c a + hAngle c a b) * Complex.I) := by
          rw [hreal1, Complex.ofReal_one, one_mul, ← Complex.exp_add, ← Complex.exp_add]
          congr 1; push_cast; ring
  have hprod_rhs : (hDir a c / hDir a b) * (hDir b a / hDir b c) * (hDir c b / hDir c a) =
      Complex.exp (↑(π - (diskEdgeArea p q + diskEdgeArea q r + diskEdgeArea r p)) * Complex.I) := by
    dsimp [a, b, c]
    rw [hDir_fromDisk p r, hDir_fromDisk p q, hDir_fromDisk q p, hDir_fromDisk q r,
        hDir_fromDisk r q, hDir_fromDisk r p]
    have hs1 : (1 - (p.val.1 ^ 2 + p.val.2 ^ 2) : ℝ) ≠ 0 := by linarith [p.2]
    have hs2 : (1 - (q.val.1 ^ 2 + q.val.2 ^ 2) : ℝ) ≠ 0 := by linarith [q.2]
    have hs3 : (1 - (r.val.1 ^ 2 + r.val.2 ^ 2) : ℝ) ≠ 0 := by linarith [r.2]
    have hconj12 : 1 - diskC q * starRingEnd ℂ (diskC p) = starRingEnd ℂ (1 - diskC p * starRingEnd ℂ (diskC q)) := by
      simp [map_sub, map_one, map_mul, mul_comm]
    have hconj23 : 1 - diskC r * starRingEnd ℂ (diskC q) = starRingEnd ℂ (1 - diskC q * starRingEnd ℂ (diskC r)) := by
      simp [map_sub, map_one, map_mul, mul_comm]
    have hconj31 : 1 - diskC p * starRingEnd ℂ (diskC r) = starRingEnd ℂ (1 - diskC r * starRingEnd ℂ (diskC p)) := by
      simp [map_sub, map_one, map_mul, mul_comm]
    have hneg1 : diskC p - diskC q = -(diskC q - diskC p) := by ring
    have hneg2 : diskC q - diskC r = -(diskC r - diskC q) := by ring
    have hneg3 : diskC r - diskC p = -(diskC p - diskC r) := by ring
    have hstep :
        (((2 / ((1 - (p.val.1 ^ 2 + p.val.2 ^ 2)) * (1 - (r.val.1 ^ 2 + r.val.2 ^ 2))) : ℝ) : ℂ) *
          ((diskC r - diskC p) * (1 - diskC p * starRingEnd ℂ (diskC r))) /
         (((2 / ((1 - (p.val.1 ^ 2 + p.val.2 ^ 2)) * (1 - (q.val.1 ^ 2 + q.val.2 ^ 2))) : ℝ) : ℂ) *
          ((diskC q - diskC p) * (1 - diskC p * starRingEnd ℂ (diskC q))))) *
        ((((2 / ((1 - (q.val.1 ^ 2 + q.val.2 ^ 2)) * (1 - (p.val.1 ^ 2 + p.val.2 ^ 2))) : ℝ) : ℂ) *
          ((diskC p - diskC q) * (1 - diskC q * starRingEnd ℂ (diskC p))) /
         (((2 / ((1 - (q.val.1 ^ 2 + q.val.2 ^ 2)) * (1 - (r.val.1 ^ 2 + r.val.2 ^ 2))) : ℝ) : ℂ) *
          ((diskC r - diskC q) * (1 - diskC q * starRingEnd ℂ (diskC r))))) *
        (((2 / ((1 - (r.val.1 ^ 2 + r.val.2 ^ 2)) * (1 - (q.val.1 ^ 2 + q.val.2 ^ 2))) : ℝ) : ℂ) *
          ((diskC q - diskC r) * (1 - diskC r * starRingEnd ℂ (diskC q))) /
         (((2 / ((1 - (r.val.1 ^ 2 + r.val.2 ^ 2)) * (1 - (p.val.1 ^ 2 + p.val.2 ^ 2))) : ℝ) : ℂ) *
          ((diskC p - diskC r) * (1 - diskC r * starRingEnd ℂ (diskC p)))))) =
        - ((starRingEnd ℂ (1 - diskC p * starRingEnd ℂ (diskC q)) / (1 - diskC p * starRingEnd ℂ (diskC q))) *
           (starRingEnd ℂ (1 - diskC q * starRingEnd ℂ (diskC r)) / (1 - diskC q * starRingEnd ℂ (diskC r))) *
           (starRingEnd ℂ (1 - diskC r * starRingEnd ℂ (diskC p)) / (1 - diskC r * starRingEnd ℂ (diskC p)))) := by
      rw [hconj12, hconj23, hconj31, hneg1, hneg2, hneg3]
      have hsc_ne : ∀ u v : Disk,
          (((2 / ((1 - (u.val.1 ^ 2 + u.val.2 ^ 2)) * (1 - (v.val.1 ^ 2 + v.val.2 ^ 2)))) : ℝ) : ℂ) ≠ 0 := by
        intro u v; exact Complex.ofReal_ne_zero.mpr (div_ne_zero (by norm_num) (mul_ne_zero (by linarith [u.2]) (by linarith [v.2])))
      have hcomm_sc : ∀ u v : Disk,
          (((2 / ((1 - (u.val.1 ^ 2 + u.val.2 ^ 2)) * (1 - (v.val.1 ^ 2 + v.val.2 ^ 2)))) : ℝ) : ℂ) =
          (((2 / ((1 - (v.val.1 ^ 2 + v.val.2 ^ 2)) * (1 - (u.val.1 ^ 2 + u.val.2 ^ 2)))) : ℝ) : ℂ) := by
        intro u v; congr 2; ring
      rw [hcomm_sc q p, hcomm_sc r q, hcomm_sc r p]
      have hpr_ne := hsc_ne p r; have hpq_ne := hsc_ne p q; have hqr_ne := hsc_ne q r
      generalize (((2 / ((1 - (p.val.1 ^ 2 + p.val.2 ^ 2)) * (1 - (r.val.1 ^ 2 + r.val.2 ^ 2)))) : ℝ) : ℂ) = spr at hpr_ne ⊢
      generalize (((2 / ((1 - (p.val.1 ^ 2 + p.val.2 ^ 2)) * (1 - (q.val.1 ^ 2 + q.val.2 ^ 2)))) : ℝ) : ℂ) = spq at hpq_ne ⊢
      generalize (((2 / ((1 - (q.val.1 ^ 2 + q.val.2 ^ 2)) * (1 - (r.val.1 ^ 2 + r.val.2 ^ 2)))) : ℝ) : ℂ) = sqr at hqr_ne ⊢
      field_simp [hpr_ne, hpq_ne, hqr_ne, hpq, hqr, hrp, h12.2.1, h23.2.1, h31.2.1]
    rw [mul_assoc, hstep, h12.2.2.1, h23.2.2.1, h31.2.2.1]
    rw [← Complex.exp_add, ← Complex.exp_add]
    have hneg_exp : (-1 : ℂ) = Complex.exp (↑π * Complex.I) := by rw [Complex.exp_pi_mul_I]
    calc -(Complex.exp (↑(-diskEdgeArea p q) * Complex.I + ↑(-diskEdgeArea q r) * Complex.I + ↑(-diskEdgeArea r p) * Complex.I))
        = (-1 : ℂ) * Complex.exp _ := by ring
      _ = Complex.exp (↑π * Complex.I) * Complex.exp _ := by rw [hneg_exp]
      _ = Complex.exp (↑(π - (diskEdgeArea p q + diskEdgeArea q r + diskEdgeArea r p)) * Complex.I) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
  have heq := hprod_lhs.symm.trans hprod_rhs
  have h1 : Complex.exp (↑(π - (diskEdgeArea p q + diskEdgeArea q r + diskEdgeArea r p)) * Complex.I) /
      Complex.exp (↑(hAngle a b c + hAngle b c a + hAngle c a b) * Complex.I) = 1 := by
    rw [← heq, div_self (Complex.exp_ne_zero _)]
  rw [← Complex.exp_sub] at h1
  convert h1 using 2; push_cast; ring

lemma hAngle_boost {u a b c : Vec3} (hu : isHPoint u) (ha : isHPoint a) (hb : isHPoint b) (hc : isHPoint c)
    (hab : a ≠ b) (hac : a ≠ c) :
    hAngle (boost u a) (boost u b) (boost u c) = hAngle a b c := by
  have ha' := isHPoint_boost hu ha; have hb' := isHPoint_boost hu hb; have hc' := isHPoint_boost hu hc
  have hab' : boost u a ≠ boost u b := fun h => hab ((mink_eq_one_iff ha hb).mp (by
    rw [← mink_boost hu, h, mink_self hb']))
  have hac' : boost u a ≠ boost u c := fun h => hac ((mink_eq_one_iff ha hc).mp (by
    rw [← mink_boost hu, h, mink_self hc']))
  apply injOn_cos ⟨hAngle_nonneg _ _ _, hAngle_le_pi _ _ _⟩ ⟨hAngle_nonneg _ _ _, hAngle_le_pi _ _ _⟩
  rw [cos_hAngle ha' hb' hc' hab' hac', cos_hAngle ha hb hc hab hac,
    mink_boost hu, mink_boost hu, mink_boost hu]

lemma eq_of_exp_eq_of_abs_lt {x y : ℝ} (h : Complex.exp (↑x * Complex.I) = Complex.exp (↑y * Complex.I))
    (hlo : -(2 * π) < x - y) (hhi : x - y < 2 * π) : x = y := by
  have hexp1 : Complex.exp (↑(x - y) * Complex.I) = 1 := by
    have h1 : Complex.exp (↑x * Complex.I) / Complex.exp (↑y * Complex.I) = 1 := by
      rw [h, div_self (Complex.exp_ne_zero _)]
    rw [← Complex.exp_sub] at h1; convert h1 using 2; push_cast; ring
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp1
  have hreal : x - y = (k : ℝ) * (2 * π) := by
    apply Complex.ofReal_injective; apply mul_right_cancel₀ Complex.I_ne_zero
    simpa [mul_assoc, mul_comm, mul_left_comm] using hk
  have hk0 : k = 0 := by
    have hlt1 : (k : ℝ) < 1 := by nlinarith [pi_pos]
    have hgt : (-1 : ℝ) < k := by nlinarith [pi_pos]
    have hk_lt : k < 1 := by exact_mod_cast hlt1
    have hk_gt : -1 < k := by exact_mod_cast hgt
    omega
  rw [hk0] at hreal; simp at hreal; linarith

lemma hAngle_sum_lt_pi {a b c : Vec3} (ha : isHPoint a) (hb : isHPoint b) (hc : isHPoint c)
    (hdet : 0 < det3 a b c) :
    hAngle a b c + hAngle b c a + hAngle c a b < π := by
  have hab : a ≠ b := fun h => by have h0 : det3 a b c = 0 := (by rw [h]; dsimp [det3]; ring); linarith
  have hbc : b ≠ c := fun h => by have h0 : det3 a b c = 0 := (by rw [h]; dsimp [det3]; ring); linarith
  have hca : c ≠ a := fun h => by have h0 : det3 a b c = 0 := (by rw [h]; dsimp [det3]; ring); linarith
  let a' := boost a a; let b' := boost a b; let c' := boost a c
  have ha' : isHPoint a' := isHPoint_boost ha ha
  have hb' : isHPoint b' := isHPoint_boost ha hb
  have hc' : isHPoint c' := isHPoint_boost ha hc
  have hdet' : 0 < det3 a' b' c' := by dsimp [a', b', c']; rwa [det3_boost ha]
  rw [← hAngle_boost ha ha hb hc hab hca.symm,
      ← hAngle_boost ha hb hc ha hbc hab.symm,
      ← hAngle_boost ha hc ha hb hca hbc.symm]
  change hAngle a' b' c' + hAngle b' c' a' + hAngle c' a' b' < π
  let p : Disk := toDisk a' ha'
  let q : Disk := toDisk b' hb'
  let r : Disk := toDisk c' hc'
  have hp0 : diskC p = 0 := by
    have hself : a' = ⟨0, 0, 1⟩ := boost_self ha
    apply Complex.ext <;> simp [p, diskC, toDisk, hself]
  have ha_eq : fromDisk p = a' := fromDisk_toDisk ha'
  have hb_eq : fromDisk q = b' := fromDisk_toDisk hb'
  have hc_eq : fromDisk r = c' := fromDisk_toDisk hc'
  have hdet_disk : 0 < q.val.1 * r.val.2 - q.val.2 * r.val.1 := by
    have h1 : det3 (fromDisk p) (fromDisk q) (fromDisk r) = det3 a' b' c' := by rw [ha_eq, hb_eq, hc_eq]
    have hp1 : p.val.1 = 0 := by simpa [diskC] using congrArg Complex.re hp0
    have hp2 : p.val.2 = 0 := by simpa [diskC] using congrArg Complex.im hp0
    have hdet_f : det3 (fromDisk p) (fromDisk q) (fromDisk r) =
        4 * (q.val.1 * r.val.2 - q.val.2 * r.val.1) /
          ((1 - (q.val.1 ^ 2 + q.val.2 ^ 2)) * (1 - (r.val.1 ^ 2 + r.val.2 ^ 2))) := by
      dsimp [det3, fromDisk]; rw [hp1, hp2]
      have h1q : 1 - (q.val.1 ^ 2 + q.val.2 ^ 2) ≠ 0 := by linarith [q.2]
      have h1r : 1 - (r.val.1 ^ 2 + r.val.2 ^ 2) ≠ 0 := by linarith [r.2]
      field_simp [h1q, h1r]; ring
    rw [hdet_f] at h1
    have hden : 0 < (1 - (q.val.1 ^ 2 + q.val.2 ^ 2)) * (1 - (r.val.1 ^ 2 + r.val.2 ^ 2)) :=
      mul_pos (by linarith [q.2]) (by linarith [r.2])
    nlinarith [div_pos_iff_of_pos_right hden |>.mp (h1.symm ▸ hdet')]
  have h23 := one_sub_diskC_mul_conj_exp q r
  set θ := diskEdgeArea q r / 2
  have hθ_pos : 0 < θ := by
    dsimp [θ, diskEdgeArea]; rw [mul_div_cancel_left₀ _ (by norm_num)]
    exact arctan_pos.mpr (div_pos hdet_disk (by have := h23.1; simp [diskC] at this; linarith))
  have hθ_lt : θ < π / 2 := by
    dsimp [θ, diskEdgeArea]; rw [mul_div_cancel_left₀ _ (by norm_num)]
    exact arctan_lt_pi_div_two _
  set zq := diskC q; set zr := diskC r
  set w := 1 - zq * starRingEnd ℂ zr
  have hzq : zq ≠ 0 := fun h => by
    have h1 : q.val.1 = 0 := by simpa [zq, diskC] using congrArg Complex.re h
    have h2 : q.val.2 = 0 := by simpa [zq, diskC] using congrArg Complex.im h
    rw [h1, h2] at hdet_disk; linarith
  have hzr : zr ≠ 0 := fun h => by
    have h1 : r.val.1 = 0 := by simpa [zr, diskC] using congrArg Complex.re h
    have h2 : r.val.2 = 0 := by simpa [zr, diskC] using congrArg Complex.im h
    rw [h1, h2] at hdet_disk; linarith
  have hzqr : zr - zq ≠ 0 := fun h => by
    have h1 : r.val.1 = q.val.1 := by simpa [zq, zr, diskC, sub_eq_zero] using congrArg Complex.re h
    have h2 : r.val.2 = q.val.2 := by simpa [zq, zr, diskC, sub_eq_zero] using congrArg Complex.im h
    rw [h1, h2] at hdet_disk; linarith
  set e1 := zr / zq
  set e2 := (-zq) / (zr - zq)
  set e3 := (zq - zr) / (-zr)
  have him_pos : ∀ z : ℂ, 0 < z.im → 0 < z.arg ∧ z.arg < π := fun z hz => by
    have hne : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
    have hs : 0 < sin z.arg := by rw [Complex.sin_arg]; exact div_pos hz (norm_pos_iff.mpr hne)
    refine ⟨by by_contra hle; push Not at hle; linarith [sin_nonpos_of_nonpos_of_neg_pi_le hle (Complex.neg_pi_lt_arg _).le],
      lt_of_le_of_ne (Complex.arg_le_pi _) (fun h => by rw [h, sin_pi] at hs; linarith)⟩
  have hαE : 0 < e1.arg ∧ e1.arg < π := him_pos e1 (by
    dsimp [e1]; rw [Complex.div_im]
    have hnum : zr.im * zq.re - zr.re * zq.im = q.val.1 * r.val.2 - q.val.2 * r.val.1 := by simp [zq, zr, diskC]; ring
    rw [← sub_div, hnum]; exact div_pos hdet_disk (Complex.normSq_pos.mpr hzq))
  have hβE : 0 < e2.arg ∧ e2.arg < π := him_pos e2 (by
    dsimp [e2]; rw [Complex.div_im]
    have hnum : (-zq).im * (zr - zq).re - (-zq).re * (zr - zq).im = q.val.1 * r.val.2 - q.val.2 * r.val.1 := by
      simp [zq, zr, diskC]; ring
    rw [← sub_div, hnum]; exact div_pos hdet_disk (Complex.normSq_pos.mpr hzqr))
  have hγE : 0 < e3.arg ∧ e3.arg < π := him_pos e3 (by
    dsimp [e3]; rw [Complex.div_im]
    have hnum : (zq - zr).im * (-zr).re - (zq - zr).re * (-zr).im = q.val.1 * r.val.2 - q.val.2 * r.val.1 := by
      simp [zq, zr, diskC]; ring
    rw [← sub_div, hnum]; exact div_pos hdet_disk (Complex.normSq_pos.mpr (neg_ne_zero.mpr hzr)))
  have heuc_sum : e1.arg + e2.arg + e3.arg = π := by
    have hprod : e1 * e2 * e3 = -1 := by dsimp [e1, e2, e3]; field_simp [hzq, hzr, hzqr]; ring
    have hn : ‖e1‖ * ‖e2‖ * ‖e3‖ = 1 := by rw [← norm_mul, ← norm_mul, hprod, norm_neg, norm_one]
    have hexp : Complex.exp (↑(e1.arg + e2.arg + e3.arg) * Complex.I) = Complex.exp (↑π * Complex.I) := by
      rw [Complex.exp_pi_mul_I, ← hprod]
      calc Complex.exp (↑(e1.arg + e2.arg + e3.arg) * Complex.I)
          = ↑(‖e1‖ * ‖e2‖ * ‖e3‖) * (Complex.exp (↑e1.arg * Complex.I) * Complex.exp (↑e2.arg * Complex.I) *
              Complex.exp (↑e3.arg * Complex.I)) := by
            rw [hn, Complex.ofReal_one, one_mul, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
        _ = ((‖e1‖ : ℂ) * Complex.exp (↑e1.arg * Complex.I)) * ((‖e2‖ : ℂ) * Complex.exp (↑e2.arg * Complex.I)) *
            ((‖e3‖ : ℂ) * Complex.exp (↑e3.arg * Complex.I)) := by push_cast; ring
        _ = e1 * e2 * e3 := by rw [Complex.norm_mul_exp_arg_mul_I, Complex.norm_mul_exp_arg_mul_I, Complex.norm_mul_exp_arg_mul_I]
    exact eq_of_exp_eq_of_abs_lt hexp (by linarith [hαE.1, hβE.1, hγE.1]) (by linarith [hαE.2, hβE.2, hγE.2])
  have hA_eq : hAngle a' b' c' = e1.arg := by
    have hA := hAngle_of_det3_pos ha' hb' hc' hdet'
    rw [hA.2.2.2.2.2.1, ← ha_eq, ← hb_eq, ← hc_eq, hDir_fromDisk p r, hDir_fromDisk p q, hp0]
    simp only [sub_zero, zero_mul, mul_one]
    set s1 : ℝ := 2 / ((1 - (p.val.1 ^ 2 + p.val.2 ^ 2)) * (1 - (r.val.1 ^ 2 + r.val.2 ^ 2)))
    set s2 : ℝ := 2 / ((1 - (p.val.1 ^ 2 + p.val.2 ^ 2)) * (1 - (q.val.1 ^ 2 + q.val.2 ^ 2)))
    have hs : 0 < s1 / s2 := div_pos (div_pos (by norm_num) (mul_pos (by linarith [p.2]) (by linarith [r.2])))
      (div_pos (by norm_num) (mul_pos (by linarith [p.2]) (by linarith [q.2])))
    have hrew : ((s1 : ℂ) * zr) / ((s2 : ℂ) * zq) = ((s1 / s2 : ℝ) : ℂ) * e1 := by
      dsimp [e1]; push_cast; ring
    rw [hrew, Complex.arg_real_mul _ hs]
  have hB_eq : hAngle b' c' a' = e2.arg - θ := by
    have hB := hAngle_of_det3_pos hb' hc' ha' (by rw [← det3_cyc]; exact hdet')
    set s1 : ℝ := 2 / ((1 - (q.val.1 ^ 2 + q.val.2 ^ 2)) * (1 - (p.val.1 ^ 2 + p.val.2 ^ 2)))
    set s2 : ℝ := 2 / ((1 - (q.val.1 ^ 2 + q.val.2 ^ 2)) * (1 - (r.val.1 ^ 2 + r.val.2 ^ 2)))
    have hs : 0 < s1 / s2 := div_pos (div_pos (by norm_num) (mul_pos (by linarith [q.2]) (by linarith [p.2])))
      (div_pos (by norm_num) (mul_pos (by linarith [q.2]) (by linarith [r.2])))
    have hB_arg : hAngle b' c' a' = (e2 / w).arg := by
      rw [hB.2.2.2.2.2.1, ← ha_eq, ← hb_eq, ← hc_eq, hDir_fromDisk q p, hDir_fromDisk q r, hp0]
      simp only [zero_sub, map_zero, mul_zero, sub_zero, mul_one]
      have hrew : ((s1 : ℂ) * (-zq)) / ((s2 : ℂ) * ((zr - zq) * w)) = ((s1 / s2 : ℝ) : ℂ) * (e2 / w) := by
        have hs2_ne : (s2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_pos (by norm_num) (mul_pos (by linarith [q.2]) (by linarith [r.2]))).ne'
        dsimp [e2]; push_cast; field_simp [hs2_ne, hzqr, h23.2.1]
      rw [hrew, Complex.arg_real_mul _ hs]
    have hz_ne : e2 / w ≠ 0 := div_ne_zero (div_ne_zero (neg_ne_zero.mpr hzq) hzqr) h23.2.1
    have hnw_ne : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h23.2.1)
    have hnz_ne : (‖e2 / w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz_ne)
    have hexp_eq : Complex.exp (↑(hAngle b' c' a') * Complex.I) = Complex.exp (↑(e2.arg - θ) * Complex.I) := by
      apply mul_left_cancel₀ hnz_ne
      rw [hB_arg, Complex.norm_mul_exp_arg_mul_I]
      have h2 := (Complex.norm_mul_exp_arg_mul_I e2).symm
      have h3 : w = (‖w‖ : ℂ) * Complex.exp (↑θ * Complex.I) := h23.2.2.2
      calc e2 / w = ((‖e2‖ : ℂ) * Complex.exp (↑e2.arg * Complex.I)) / ((‖w‖ : ℂ) * Complex.exp (↑θ * Complex.I)) := by
            conv_lhs => rw [h2, h3]
        _ = ((‖e2‖ / ‖w‖ : ℝ) : ℂ) * (Complex.exp (↑e2.arg * Complex.I) / Complex.exp (↑θ * Complex.I)) := by
            push_cast; ring
        _ = (‖e2 / w‖ : ℂ) * Complex.exp (↑(e2.arg - θ) * Complex.I) := by
            have hnd : ‖e2‖ / ‖w‖ = ‖e2 / w‖ := (norm_div e2 w).symm
            rw [hnd, ← Complex.exp_sub]; congr 2; push_cast; ring
    exact eq_of_exp_eq_of_abs_lt hexp_eq
      (by linarith [hB.2.2.2.1, hβE.2, hθ_pos]) (by linarith [hB.2.2.2.2.1, hβE.1, hθ_lt])
  have hC_eq : hAngle c' a' b' = e3.arg - θ := by
    have hC := hAngle_of_det3_pos hc' ha' hb' (by rw [det3_cyc]; exact hdet')
    set s1 : ℝ := 2 / ((1 - (r.val.1 ^ 2 + r.val.2 ^ 2)) * (1 - (q.val.1 ^ 2 + q.val.2 ^ 2)))
    set s2 : ℝ := 2 / ((1 - (r.val.1 ^ 2 + r.val.2 ^ 2)) * (1 - (p.val.1 ^ 2 + p.val.2 ^ 2)))
    have hs : 0 < s1 / s2 := div_pos (div_pos (by norm_num) (mul_pos (by linarith [r.2]) (by linarith [q.2])))
      (div_pos (by norm_num) (mul_pos (by linarith [r.2]) (by linarith [p.2])))
    have hconj : 1 - zr * starRingEnd ℂ zq = starRingEnd ℂ w := by
      simp [w, map_sub, map_one, map_mul, mul_comm]
    have hC_arg : hAngle c' a' b' = (e3 * starRingEnd ℂ w).arg := by
      rw [hC.2.2.2.2.2.1, ← ha_eq, ← hb_eq, ← hc_eq, hDir_fromDisk r q, hDir_fromDisk r p, hp0, hconj]
      simp only [zero_sub, map_zero, mul_zero, sub_zero, mul_one]
      have hrew : ((s1 : ℂ) * ((zq - zr) * starRingEnd ℂ w)) / ((s2 : ℂ) * (-zr)) =
          ((s1 / s2 : ℝ) : ℂ) * (e3 * starRingEnd ℂ w) := by
        dsimp [e3]; push_cast; ring
      rw [hrew, Complex.arg_real_mul _ hs]
    have hz_ne : e3 * starRingEnd ℂ w ≠ 0 :=
      mul_ne_zero (div_ne_zero (fun h => hzqr (by linear_combination -h)) (neg_ne_zero.mpr hzr)) (by simpa using h23.2.1)
    have hnz_ne : (‖e3 * starRingEnd ℂ w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz_ne)
    have hexp_eq : Complex.exp (↑(hAngle c' a' b') * Complex.I) = Complex.exp (↑(e3.arg - θ) * Complex.I) := by
      apply mul_left_cancel₀ hnz_ne
      rw [hC_arg, Complex.norm_mul_exp_arg_mul_I]
      have h2 := (Complex.norm_mul_exp_arg_mul_I e3).symm
      have h3 : starRingEnd ℂ w = (‖w‖ : ℂ) * Complex.exp (↑(-θ) * Complex.I) := by
        have hp' : w = (‖w‖ : ℂ) * Complex.exp (↑θ * Complex.I) := h23.2.2.2
        conv_lhs => rw [hp']
        rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
        simp [map_mul, Complex.conj_ofReal, Complex.conj_I]
      calc e3 * starRingEnd ℂ w
          = ((‖e3‖ : ℂ) * Complex.exp (↑e3.arg * Complex.I)) * ((‖w‖ : ℂ) * Complex.exp (↑(-θ) * Complex.I)) := by
            conv_lhs => rw [h2, h3]
        _ = ((‖e3‖ * ‖w‖ : ℝ) : ℂ) * (Complex.exp (↑e3.arg * Complex.I) * Complex.exp (↑(-θ) * Complex.I)) := by
            push_cast; ring
        _ = (‖e3 * starRingEnd ℂ w‖ : ℂ) * Complex.exp (↑(e3.arg - θ) * Complex.I) := by
            rw [norm_mul, Complex.norm_conj, ← Complex.exp_add]; congr 2; push_cast; ring
    exact eq_of_exp_eq_of_abs_lt hexp_eq
      (by linarith [hC.2.2.2.1, hγE.2, hθ_pos]) (by linarith [hC.2.2.2.2.1, hγE.1, hθ_lt])
  linarith

noncomputable def fromKlein (q : ℝ × ℝ) : Vec3 :=
  let s := sqrt (1 - q.1 ^ 2 - q.2 ^ 2)
  ⟨q.1 / s, q.2 / s, 1 / s⟩

lemma isHPoint_fromKlein {q : ℝ × ℝ} (hq : q.1 ^ 2 + q.2 ^ 2 < 1) : isHPoint (fromKlein q) := by
  have h1 : 0 < 1 - q.1 ^ 2 - q.2 ^ 2 := by linarith
  have hs : 0 < sqrt (1 - q.1 ^ 2 - q.2 ^ 2) := sqrt_pos.mpr h1
  refine ⟨div_pos one_pos hs, ?_⟩
  dsimp [fromKlein]
  rw [div_pow, div_pow, div_pow, sq_sqrt h1.le]
  field_simp [h1.ne']

lemma fromKlein_klein {v : Vec3} (hv : isHPoint v) : fromKlein (klein v) = v := by
  have ht : 0 < v.t := hv.1
  have hsq : 1 - (v.x / v.t) ^ 2 - (v.y / v.t) ^ 2 = (1 / v.t) ^ 2 := by
    field_simp [ht.ne']; linarith [hv.2]
  have hs : sqrt (1 - (v.x / v.t) ^ 2 - (v.y / v.t) ^ 2) = 1 / v.t := by
    rw [hsq, sqrt_sq (by positivity)]
  apply Vec3.ext <;> dsimp [fromKlein, klein] <;> rw [hs] <;> field_simp [ht.ne']

lemma klein_fromKlein {q : ℝ × ℝ} (hq : q.1 ^ 2 + q.2 ^ 2 < 1) : klein (fromKlein q) = q := by
  have hs : sqrt (1 - q.1 ^ 2 - q.2 ^ 2) ≠ 0 := (sqrt_pos.mpr (by linarith)).ne'
  exact Prod.ext (by dsimp [klein, fromKlein]; field_simp [hs]) (by dsimp [klein, fromKlein]; field_simp [hs])

lemma diskEdgeArea_lt_pi_div_six_of_small {u v : Vec3} (hu : isHPoint u) (hv : isHPoint v)
    (hku : (klein u).1 ^ 2 + (klein u).2 ^ 2 < 1 / 16)
    (hkv : (klein v).1 ^ 2 + (klein v).2 ^ 2 < 1 / 16) :
    |diskEdgeArea (toDisk u hu) (toDisk v hv)| < π / 6 := by
  have hru : (u.x / (u.t + 1)) ^ 2 + (u.y / (u.t + 1)) ^ 2 < 1 / 16 := by
    have hle : (u.x / (u.t + 1)) ^ 2 + (u.y / (u.t + 1)) ^ 2 ≤ (u.x / u.t) ^ 2 + (u.y / u.t) ^ 2 := by
      have hsq : u.t ^ 2 ≤ (u.t + 1) ^ 2 := by nlinarith [hu.1]
      rw [div_pow, div_pow, ← add_div, div_pow, div_pow, ← add_div]
      exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hu.1) hsq
    exact hle.trans_lt hku
  have hrv : (v.x / (v.t + 1)) ^ 2 + (v.y / (v.t + 1)) ^ 2 < 1 / 16 := by
    have hle : (v.x / (v.t + 1)) ^ 2 + (v.y / (v.t + 1)) ^ 2 ≤ (v.x / v.t) ^ 2 + (v.y / v.t) ^ 2 := by
      have hsq : v.t ^ 2 ≤ (v.t + 1) ^ 2 := by nlinarith [hv.1]
      rw [div_pow, div_pow, ← add_div, div_pow, div_pow, ← add_div]
      exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hv.1) hsq
    exact hle.trans_lt hkv
  set x := u.x / (u.t + 1); set y := u.y / (u.t + 1)
  set x' := v.x / (v.t + 1); set y' := v.y / (v.t + 1)
  have hnum : (x * y' - y * x') ^ 2 < (1 / 16 : ℝ) ^ 2 := by
    have hcs : (x * y' - y * x') ^ 2 ≤ (x ^ 2 + y ^ 2) * (x' ^ 2 + y' ^ 2) := by
      nlinarith [sq_nonneg (x * x' + y * y')]
    have hprod : (x ^ 2 + y ^ 2) * (x' ^ 2 + y' ^ 2) < (1 / 16) * (1 / 16) :=
      mul_lt_mul'' hru hrv (by positivity) (by positivity)
    linarith
  have hdot : (x * x' + y * y') ^ 2 < (1 / 16 : ℝ) ^ 2 := by
    have hcs : (x * x' + y * y') ^ 2 ≤ (x ^ 2 + y ^ 2) * (x' ^ 2 + y' ^ 2) := by
      nlinarith [sq_nonneg (x * y' - y * x')]
    have hprod : (x ^ 2 + y ^ 2) * (x' ^ 2 + y' ^ 2) < (1 / 16) * (1 / 16) :=
      mul_lt_mul'' hru hrv (by positivity) (by positivity)
    linarith
  have hden : 15 / 16 < 1 - x * x' - y * y' := by nlinarith
  have habs_num : |x * y' - y * x'| < 1 / 16 := abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  have hratio : |(x * y' - y * x') / (1 - x * x' - y * y')| < 1 / 15 := by
    rw [abs_div, abs_of_pos (show 0 < 1 - x * x' - y * y' by linarith), div_lt_iff₀ (by linarith)]; linarith
  have htan : (1 / 15 : ℝ) < tan (π / 12) := by
    have hpi : 3 < π := pi_gt_three
    have hpi4 : π < 4 := pi_lt_four
    have hcos_pos : 0 < cos (π / 12) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hcos_le : cos (π / 12) ≤ 1 := cos_le_one _
    have hsin_ge : π / 12 - (π / 12) ^ 3 / 6 ≤ sin (π / 12) := sin_ge_sub_cube (by linarith)
    have hcube : (π / 12) ^ 3 < (1 / 3 : ℝ) ^ 3 := by
      have : π / 12 < 1 / 3 := by linarith
      nlinarith [sq_nonneg (π / 12)]
    rw [tan_eq_sin_div_cos, lt_div_iff₀ hcos_pos]; nlinarith
  dsimp [diskEdgeArea, toDisk]
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have harc : |arctan ((x * y' - y * x') / (1 - x * x' - y * y'))| < π / 12 := by
    rw [abs_lt]
    have ⟨hlo', hhi'⟩ := abs_lt.mp hratio
    refine ⟨?_, ?_⟩
    · have := arctan_strictMono (hlo'.trans' (neg_lt_neg htan))
      rwa [arctan_neg, arctan_tan (by linarith [pi_pos]) (by linarith [pi_pos])] at this
    · have := arctan_strictMono (hhi'.trans htan)
      rwa [arctan_tan (by linarith [pi_pos]) (by linarith [pi_pos])] at this
  linarith

lemma tri_area_eq_disk_edges {a b c : Vec3} (ha : isHPoint a) (hb : isHPoint b) (hc : isHPoint c)
    (hdet : 0 < det3 a b c) :
    π - (hAngle a b c + hAngle b c a + hAngle c a b) =
      diskEdgeArea (toDisk a ha) (toDisk b hb) +
      diskEdgeArea (toDisk b hb) (toDisk c hc) +
      diskEdgeArea (toDisk c hc) (toDisk a ha) := by
  let qa := klein a; let qb := klein b; let qc := klein c
  have hqa : qa.1 ^ 2 + qa.2 ^ 2 < 1 := klein_norm_sq_lt_one ha
  have hqb : qb.1 ^ 2 + qb.2 ^ 2 < 1 := klein_norm_sq_lt_one hb
  have hqc : qc.1 ^ 2 + qc.2 ^ 2 < 1 := klein_norm_sq_lt_one hc
  have hor0 : 0 < orient qa qb qc := by
    rw [orient_klein ha hb hc]
    exact div_pos hdet (mul_pos (mul_pos ha.1 hb.1) hc.1)
  let scale : ℝ → ℝ × ℝ → ℝ × ℝ := fun t q => (t * q.1, t * q.2)
  let at_ : ℝ → Vec3 := fun t => fromKlein (scale t qa)
  let bt_ : ℝ → Vec3 := fun t => fromKlein (scale t qb)
  let ct_ : ℝ → Vec3 := fun t => fromKlein (scale t qc)
  have hsq_lt : ∀ {q : ℝ × ℝ}, q.1 ^ 2 + q.2 ^ 2 < 1 → ∀ {t : ℝ}, 0 < t → t ≤ 1 →
      (scale t q).1 ^ 2 + (scale t q).2 ^ 2 < 1 := fun {q} hq {t} ht0 ht1 => by
    dsimp [scale]
    have ht2 : t ^ 2 ≤ 1 := by nlinarith
    have hnn : 0 ≤ q.1 ^ 2 + q.2 ^ 2 := by positivity
    nlinarith
  have hpt : ∀ {t : ℝ}, 0 < t → t ≤ 1 → isHPoint (at_ t) ∧ isHPoint (bt_ t) ∧ isHPoint (ct_ t) :=
    fun ht0 ht1 => ⟨isHPoint_fromKlein (hsq_lt hqa ht0 ht1),
      isHPoint_fromKlein (hsq_lt hqb ht0 ht1), isHPoint_fromKlein (hsq_lt hqc ht0 ht1)⟩
  have hdet_t : ∀ {t : ℝ}, 0 < t → t ≤ 1 → 0 < det3 (at_ t) (bt_ t) (ct_ t) := fun {t} ht0 ht1 => by
    obtain ⟨hat, hbt, hct⟩ := hpt ht0 ht1
    have hor : orient (klein (at_ t)) (klein (bt_ t)) (klein (ct_ t)) = t ^ 2 * orient qa qb qc := by
      rw [klein_fromKlein (hsq_lt hqa ht0 ht1), klein_fromKlein (hsq_lt hqb ht0 ht1),
          klein_fromKlein (hsq_lt hqc ht0 ht1)]
      dsimp [orient, scale]; ring
    rw [orient_klein hat hbt hct] at hor
    have hpos : 0 < t ^ 2 * orient qa qb qc := mul_pos (sq_pos_of_pos ht0) hor0
    rw [← hor] at hpos
    exact (div_pos_iff_of_pos_right (mul_pos (mul_pos hat.1 hbt.1) hct.1)).mp hpos
  let dArea : Vec3 → Vec3 → ℝ := fun u v =>
    2 * arctan (((u.x / (u.t + 1)) * (v.y / (v.t + 1)) - (u.y / (u.t + 1)) * (v.x / (v.t + 1))) /
      (1 - (u.x / (u.t + 1)) * (v.x / (v.t + 1)) - (u.y / (u.t + 1)) * (v.y / (v.t + 1))))
  let angF : Vec3 → Vec3 → Vec3 → ℝ := fun u v w =>
    arccos ((mink u v * mink u w - mink v w) / (sqrt (mink u v ^ 2 - 1) * sqrt (mink u w ^ 2 - 1)))
  let f : ℝ → ℝ := fun t =>
    (π - (angF (at_ t) (bt_ t) (ct_ t) + angF (bt_ t) (ct_ t) (at_ t) + angF (ct_ t) (at_ t) (bt_ t))) -
    (dArea (at_ t) (bt_ t) + dArea (bt_ t) (ct_ t) + dArea (ct_ t) (at_ t))
  have hf_eq : ∀ {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1),
      f t = (π - (hAngle (at_ t) (bt_ t) (ct_ t) + hAngle (bt_ t) (ct_ t) (at_ t) + hAngle (ct_ t) (at_ t) (bt_ t))) -
        (diskEdgeArea (toDisk (at_ t) (hpt ht0 ht1).1) (toDisk (bt_ t) (hpt ht0 ht1).2.1) +
         diskEdgeArea (toDisk (bt_ t) (hpt ht0 ht1).2.1) (toDisk (ct_ t) (hpt ht0 ht1).2.2) +
         diskEdgeArea (toDisk (ct_ t) (hpt ht0 ht1).2.2) (toDisk (at_ t) (hpt ht0 ht1).1)) := by
    intro t ht0 ht1
    obtain ⟨hat, hbt, hct⟩ := hpt ht0 ht1
    have hdt := hdet_t ht0 ht1
    have hab : at_ t ≠ bt_ t := fun h => by have h0 : det3 (at_ t) (bt_ t) (ct_ t) = 0 := (by rw [h]; dsimp [det3]; ring); linarith
    have hbc : bt_ t ≠ ct_ t := fun h => by have h0 : det3 (at_ t) (bt_ t) (ct_ t) = 0 := (by rw [h]; dsimp [det3]; ring); linarith
    have hca : ct_ t ≠ at_ t := fun h => by have h0 : det3 (at_ t) (bt_ t) (ct_ t) = 0 := (by rw [h]; dsimp [det3]; ring); linarith
    have h1 : angF (at_ t) (bt_ t) (ct_ t) = hAngle (at_ t) (bt_ t) (ct_ t) := by
      dsimp [angF]; rw [← cos_hAngle hat hbt hct hab hca.symm, arccos_cos (hAngle_nonneg _ _ _) (hAngle_le_pi _ _ _)]
    have h2 : angF (bt_ t) (ct_ t) (at_ t) = hAngle (bt_ t) (ct_ t) (at_ t) := by
      dsimp [angF]; rw [← cos_hAngle hbt hct hat hbc hab.symm, arccos_cos (hAngle_nonneg _ _ _) (hAngle_le_pi _ _ _)]
    have h3 : angF (ct_ t) (at_ t) (bt_ t) = hAngle (ct_ t) (at_ t) (bt_ t) := by
      dsimp [angF]; rw [← cos_hAngle hct hat hbt hca hbc.symm, arccos_cos (hAngle_nonneg _ _ _) (hAngle_le_pi _ _ _)]
    dsimp only [f, dArea, diskEdgeArea, toDisk]
    rw [h1, h2, h3]
  have hexp_t : ∀ {t : ℝ}, 0 < t → t ≤ 1 → Complex.exp (↑(f t) * Complex.I) = 1 := fun {t} ht0 ht1 => by
    obtain ⟨hat, hbt, hct⟩ := hpt ht0 ht1
    rw [hf_eq ht0 ht1]
    have h := exp_tri_area_sub_diskEdges (toDisk (at_ t) hat) (toDisk (bt_ t) hbt) (toDisk (ct_ t) hct)
      (by rw [fromDisk_toDisk hat, fromDisk_toDisk hbt, fromDisk_toDisk hct]; exact hdet_t ht0 ht1)
    rwa [fromDisk_toDisk hat, fromDisk_toDisk hbt, fromDisk_toDisk hct] at h
  have hf_quarter : f (1 / 4) = 0 := by
    have ht0 : (0 : ℝ) < 1 / 4 := by norm_num
    have ht1 : (1 / 4 : ℝ) ≤ 1 := by norm_num
    obtain ⟨hat, hbt, hct⟩ := hpt ht0 ht1
    have hdt := hdet_t ht0 ht1
    have hsum_lt := hAngle_sum_lt_pi hat hbt hct hdt
    have hsum_nn : 0 ≤ hAngle (at_ (1/4)) (bt_ (1/4)) (ct_ (1/4)) +
        hAngle (bt_ (1/4)) (ct_ (1/4)) (at_ (1/4)) +
        hAngle (ct_ (1/4)) (at_ (1/4)) (bt_ (1/4)) := by
      linarith [hAngle_nonneg (at_ (1/4)) (bt_ (1/4)) (ct_ (1/4)),
        hAngle_nonneg (bt_ (1/4)) (ct_ (1/4)) (at_ (1/4)),
        hAngle_nonneg (ct_ (1/4)) (at_ (1/4)) (bt_ (1/4))]
    have hk_q : ∀ {q : ℝ × ℝ}, q.1 ^ 2 + q.2 ^ 2 < 1 →
        (klein (fromKlein (scale (1 / 4) q))).1 ^ 2 + (klein (fromKlein (scale (1 / 4) q))).2 ^ 2 < 1 / 16 := by
      intro q hq
      rw [klein_fromKlein (hsq_lt hq ht0 ht1)]
      dsimp [scale]; nlinarith
    have he1 := diskEdgeArea_lt_pi_div_six_of_small hat hbt (hk_q hqa) (hk_q hqb)
    have he2 := diskEdgeArea_lt_pi_div_six_of_small hbt hct (hk_q hqb) (hk_q hqc)
    have he3 := diskEdgeArea_lt_pi_div_six_of_small hct hat (hk_q hqc) (hk_q hqa)
    have hfeq := hf_eq ht0 ht1
    have hlo_f : -(π / 2) < f (1 / 4) := by
      rw [hfeq]; linarith [(abs_lt.mp he1).2, (abs_lt.mp he2).2, (abs_lt.mp he3).2]
    have hhi_f : f (1 / 4) < 3 * π / 2 := by
      rw [hfeq]; linarith [(abs_lt.mp he1).1, (abs_lt.mp he2).1, (abs_lt.mp he3).1]
    exact eq_of_exp_eq_of_abs_lt (by rw [hexp_t ht0 ht1]; simp) (by linarith [pi_pos]) (by linarith [pi_pos])
  have hcont_pt : ∀ {q : ℝ × ℝ}, q.1 ^ 2 + q.2 ^ 2 < 1 →
      ContinuousOn (fun t : ℝ => (fromKlein (scale t q)).x) (Icc (1 / 4) 1) ∧
      ContinuousOn (fun t : ℝ => (fromKlein (scale t q)).y) (Icc (1 / 4) 1) ∧
      ContinuousOn (fun t : ℝ => (fromKlein (scale t q)).t) (Icc (1 / 4) 1) := by
    intro q hq
    have hne : ∀ t ∈ Icc (1 / 4 : ℝ) 1, sqrt (1 - (t * q.1) ^ 2 - (t * q.2) ^ 2) ≠ 0 := by
      intro t ht
      have hlt := hsq_lt hq (by linarith [ht.1]) ht.2
      dsimp [scale] at hlt
      exact (sqrt_pos.mpr (by linarith)).ne'
    have hcs : ContinuousOn (fun t : ℝ => sqrt (1 - (t * q.1) ^ 2 - (t * q.2) ^ 2)) (Icc (1 / 4) 1) := by
      fun_prop
    exact ⟨ContinuousOn.div (by fun_prop) hcs hne, ContinuousOn.div (by fun_prop) hcs hne,
      ContinuousOn.div continuousOn_const hcs hne⟩
  have hca := hcont_pt hqa; have hcb := hcont_pt hqb; have hcc := hcont_pt hqc
  have hcont_mink : ∀ {u v : ℝ → Vec3},
      (ContinuousOn (fun t => (u t).x) (Icc (1/4) 1) ∧ ContinuousOn (fun t => (u t).y) (Icc (1/4) 1) ∧ ContinuousOn (fun t => (u t).t) (Icc (1/4) 1)) →
      (ContinuousOn (fun t => (v t).x) (Icc (1/4) 1) ∧ ContinuousOn (fun t => (v t).y) (Icc (1/4) 1) ∧ ContinuousOn (fun t => (v t).t) (Icc (1/4) 1)) →
      ContinuousOn (fun t => mink (u t) (v t)) (Icc (1/4) 1) := fun hu hv =>
    ((hu.2.2.mul hv.2.2).sub (hu.1.mul hv.1)).sub (hu.2.1.mul hv.2.1)
  have hcont_ang : ∀ {u v w : ℝ → Vec3},
      (∀ t ∈ Icc (1/4 : ℝ) 1, isHPoint (u t) ∧ isHPoint (v t) ∧ isHPoint (w t) ∧ u t ≠ v t ∧ u t ≠ w t) →
      (ContinuousOn (fun t => (u t).x) (Icc (1/4) 1) ∧ ContinuousOn (fun t => (u t).y) (Icc (1/4) 1) ∧ ContinuousOn (fun t => (u t).t) (Icc (1/4) 1)) →
      (ContinuousOn (fun t => (v t).x) (Icc (1/4) 1) ∧ ContinuousOn (fun t => (v t).y) (Icc (1/4) 1) ∧ ContinuousOn (fun t => (v t).t) (Icc (1/4) 1)) →
      (ContinuousOn (fun t => (w t).x) (Icc (1/4) 1) ∧ ContinuousOn (fun t => (w t).y) (Icc (1/4) 1) ∧ ContinuousOn (fun t => (w t).t) (Icc (1/4) 1)) →
      ContinuousOn (fun t => angF (u t) (v t) (w t)) (Icc (1/4) 1) := by
    intro u v w hne hu hv hw
    have hm1 := hcont_mink hu hv; have hm2 := hcont_mink hu hw; have hm3 := hcont_mink hv hw
    have hnum := (hm1.mul hm2).sub hm3
    have hden := (((hm1.pow 2).sub (continuousOn_const (c := (1 : ℝ)))).sqrt).mul (((hm2.pow 2).sub (continuousOn_const (c := (1 : ℝ)))).sqrt)
    have hden_ne : ∀ t ∈ Icc (1/4 : ℝ) 1, sqrt (mink (u t) (v t) ^ 2 - 1) * sqrt (mink (u t) (w t) ^ 2 - 1) ≠ 0 := by
      intro t ht
      obtain ⟨hut, hvt, hwt, huv, huw⟩ := hne t ht
      have h1 : 1 < mink (u t) (v t) := lt_of_le_of_ne (mink_ge_one hut hvt) (fun h => huv ((mink_eq_one_iff hut hvt).mp h.symm))
      have h2 : 1 < mink (u t) (w t) := lt_of_le_of_ne (mink_ge_one hut hwt) (fun h => huw ((mink_eq_one_iff hut hwt).mp h.symm))
      exact mul_ne_zero (sqrt_pos.mpr (by nlinarith)).ne' (sqrt_pos.mpr (by nlinarith)).ne'
    exact continuous_arccos.comp_continuousOn (hnum.div hden hden_ne)
  have hcont_dArea : ∀ {u v : ℝ → Vec3},
      (∀ t ∈ Icc (1/4 : ℝ) 1, isHPoint (u t) ∧ isHPoint (v t)) →
      (ContinuousOn (fun t => (u t).x) (Icc (1/4) 1) ∧ ContinuousOn (fun t => (u t).y) (Icc (1/4) 1) ∧ ContinuousOn (fun t => (u t).t) (Icc (1/4) 1)) →
      (ContinuousOn (fun t => (v t).x) (Icc (1/4) 1) ∧ ContinuousOn (fun t => (v t).y) (Icc (1/4) 1) ∧ ContinuousOn (fun t => (v t).t) (Icc (1/4) 1)) →
      ContinuousOn (fun t => dArea (u t) (v t)) (Icc (1/4) 1) := by
    intro u v hhp hu hv
    have hux : ContinuousOn (fun t => (u t).x / ((u t).t + 1)) (Icc (1/4) 1) :=
      hu.1.div (hu.2.2.add (continuousOn_const (c := (1 : ℝ)))) (fun t ht => (by linarith [(hhp t ht).1.1] : (0 : ℝ) < (u t).t + 1).ne')
    have huy : ContinuousOn (fun t => (u t).y / ((u t).t + 1)) (Icc (1/4) 1) :=
      hu.2.1.div (hu.2.2.add (continuousOn_const (c := (1 : ℝ)))) (fun t ht => (by linarith [(hhp t ht).1.1] : (0 : ℝ) < (u t).t + 1).ne')
    have hvx : ContinuousOn (fun t => (v t).x / ((v t).t + 1)) (Icc (1/4) 1) :=
      hv.1.div (hv.2.2.add (continuousOn_const (c := (1 : ℝ)))) (fun t ht => (by linarith [(hhp t ht).2.1] : (0 : ℝ) < (v t).t + 1).ne')
    have hvy : ContinuousOn (fun t => (v t).y / ((v t).t + 1)) (Icc (1/4) 1) :=
      hv.2.1.div (hv.2.2.add (continuousOn_const (c := (1 : ℝ)))) (fun t ht => (by linarith [(hhp t ht).2.1] : (0 : ℝ) < (v t).t + 1).ne')
    have hnum := (hux.mul hvy).sub (huy.mul hvx)
    have hden := ((continuousOn_const (c := (1 : ℝ))).sub (hux.mul hvx)).sub (huy.mul hvy)
    have hden_ne : ∀ t ∈ Icc (1/4 : ℝ) 1,
        1 - (u t).x / ((u t).t + 1) * ((v t).x / ((v t).t + 1)) -
        (u t).y / ((u t).t + 1) * ((v t).y / ((v t).t + 1)) ≠ 0 := by
      intro t ht
      have h1 := (toDisk (u t) (hhp t ht).1).2
      have h2 := (toDisk (v t) (hhp t ht).2).2
      dsimp [toDisk] at h1 h2
      nlinarith [sq_nonneg ((u t).x / ((u t).t + 1) - (v t).x / ((v t).t + 1)),
        sq_nonneg ((u t).y / ((u t).t + 1) - (v t).y / ((v t).t + 1))]
    exact continuousOn_const.mul (continuous_arctan.comp_continuousOn (hnum.div hden hden_ne))
  have hne_all : ∀ t ∈ Icc (1/4 : ℝ) 1,
      isHPoint (at_ t) ∧ isHPoint (bt_ t) ∧ isHPoint (ct_ t) ∧
      at_ t ≠ bt_ t ∧ bt_ t ≠ ct_ t ∧ ct_ t ≠ at_ t := by
    intro t ht
    obtain ⟨hat, hbt, hct⟩ := hpt (by linarith [ht.1]) ht.2
    have hdt := hdet_t (by linarith [ht.1]) ht.2
    refine ⟨hat, hbt, hct,
      fun h => by have h0 : det3 (at_ t) (bt_ t) (ct_ t) = 0 := (by rw [h]; dsimp [det3]; ring); linarith,
      fun h => by have h0 : det3 (at_ t) (bt_ t) (ct_ t) = 0 := (by rw [h]; dsimp [det3]; ring); linarith,
      fun h => by have h0 : det3 (at_ t) (bt_ t) (ct_ t) = 0 := (by rw [h]; dsimp [det3]; ring); linarith⟩
  have hf_cont : ContinuousOn f (Icc (1/4) 1) := by
    have h1 := hcont_ang (fun t ht => by obtain ⟨a1,a2,a3,a4,_,a6⟩ := hne_all t ht; exact ⟨a1,a2,a3,a4,a6.symm⟩) hca hcb hcc
    have h2 := hcont_ang (fun t ht => by obtain ⟨a1,a2,a3,a4,a5,_⟩ := hne_all t ht; exact ⟨a2,a3,a1,a5,a4.symm⟩) hcb hcc hca
    have h3 := hcont_ang (fun t ht => by obtain ⟨a1,a2,a3,_,a5,a6⟩ := hne_all t ht; exact ⟨a3,a1,a2,a6,a5.symm⟩) hcc hca hcb
    have h4 := hcont_dArea (fun t ht => ⟨(hne_all t ht).1, (hne_all t ht).2.1⟩) hca hcb
    have h5 := hcont_dArea (fun t ht => ⟨(hne_all t ht).2.1, (hne_all t ht).2.2.1⟩) hcb hcc
    have h6 := hcont_dArea (fun t ht => ⟨(hne_all t ht).2.2.1, (hne_all t ht).1⟩) hcc hca
    exact (continuousOn_const.sub ((h1.add h2).add h3)).sub ((h4.add h5).add h6)
  have hf1 : f 1 = 0 := by
    by_contra hne
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (hexp_t (by norm_num) le_rfl)
    have hreal : f 1 = (k : ℝ) * (2 * π) := by
      apply Complex.ofReal_injective; apply mul_right_cancel₀ Complex.I_ne_zero
      simpa [mul_assoc, mul_comm, mul_left_comm] using hk
    have hk_ne : k ≠ 0 := fun h => hne (by rw [hreal, h]; simp)
    rcases lt_or_gt_of_ne hk_ne with hk_neg | hk_pos
    · have hf1_le : f 1 ≤ -π := by
        have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
        nlinarith [pi_pos]
      have hmem : -π ∈ Icc (f 1) (f (1/4)) := ⟨hf1_le, by rw [hf_quarter]; linarith [pi_pos]⟩
      obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc' (by norm_num : (1/4 : ℝ) ≤ 1) hf_cont hmem
      have h1 := hexp_t (by linarith [hs.1]) hs.2
      rw [hfs, Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I] at h1
      norm_num at h1
    · have hf1_ge : π ≤ f 1 := by
        have : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
        nlinarith [pi_pos]
      have hmem : π ∈ Icc (f (1/4)) (f 1) := ⟨by rw [hf_quarter]; linarith [pi_pos], hf1_ge⟩
      obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc (by norm_num : (1/4 : ℝ) ≤ 1) hf_cont hmem
      have h1 := hexp_t (by linarith [hs.1]) hs.2
      rw [hfs, Complex.exp_pi_mul_I] at h1
      norm_num at h1
  have h1 := hf_eq (by norm_num : (0 : ℝ) < 1) le_rfl
  rw [hf1] at h1
  have hat1 : at_ 1 = a := by dsimp [at_, scale]; simp only [one_mul]; exact fromKlein_klein ha
  have hbt1 : bt_ 1 = b := by dsimp [bt_, scale]; simp only [one_mul]; exact fromKlein_klein hb
  have hct1 : ct_ 1 = c := by dsimp [ct_, scale]; simp only [one_mul]; exact fromKlein_klein hc
  simp only [hat1, hbt1, hct1] at h1
  linarith

/-! ## Module C (Part 1): Rhombus angle bounds and square identity -/

lemma equilateral_angle {a b c : Vec3} {d : ℝ} (hd : 0 < d)
    (ha : isHPoint a) (hb : isHPoint b) (hc : isHPoint c)
    (hab : mink a b = cosh d) (hac : mink a c = cosh d) (hbc : mink b c = cosh d) :
    hAngle a b c = alpha d := by
  have hc1 : 1 < cosh d := one_lt_cosh_of_pos hd
  have hne1 : a ≠ b := fun h => by rw [h, mink_self hb] at hab; linarith
  have hne2 : a ≠ c := fun h => by rw [h, mink_self hc] at hac; linarith
  apply injOn_cos ⟨hAngle_nonneg _ _ _, hAngle_le_pi _ _ _⟩ ⟨(alpha_pos d).le, by linarith [alpha_lt_pi_div_three hd, pi_pos]⟩
  rw [cos_hAngle ha hb hc hne1 hne2, hab, hac, hbc]
  have hca : cos (alpha d) = cosh d / (1 + cosh d) := by
    dsimp [alpha]
    exact cos_arccos (by linarith [div_nonneg (cosh_pos d).le (by positivity : (0 : ℝ) ≤ 1 + cosh d)])
      ((div_le_one (by positivity)).2 (by linarith))
  rw [hca, mul_self_sqrt (by nlinarith)]
  have hd1 : cosh d ^ 2 - 1 ≠ 0 := by nlinarith
  have hd2 : 1 + cosh d ≠ 0 := by linarith
  field_simp [hd1, hd2]; ring

lemma isosceles_base_angle_bounds {a b c : Vec3} {d : ℝ} (hd : 0 < d)
    (ha : isHPoint a) (hb : isHPoint b) (hc : isHPoint c)
    (hdet : 0 < det3 a b c)
    (hac : mink a c = cosh d) (hbc : mink b c = cosh d) (hab : cosh d < mink a b) :
    let θ := hAngle a b c
    0 < θ ∧ θ < alpha d ∧ θ < π / 2 ∧
    cos θ ^ 2 = cosh d ^ 2 * (mink a b - 1) / ((cosh d ^ 2 - 1) * (mink a b + 1)) ∧
    alpha d < hAngle c a b := by
  intro θ
  have hc1 : 1 < cosh d := one_lt_cosh_of_pos hd
  have hx1 : 1 < mink a b := hc1.trans hab
  have hne_ab : a ≠ b := fun h => by rw [h, mink_self hb] at hx1; linarith
  have hne_ac : a ≠ c := fun h => by rw [h, mink_self hc] at hac; linarith
  have hne_bc : b ≠ c := fun h => by rw [h, mink_self hc] at hbc; linarith
  have hcos_θ : cos θ = (mink a b * cosh d - cosh d) / (sqrt (mink a b ^ 2 - 1) * sqrt (cosh d ^ 2 - 1)) := by
    dsimp [θ]; rw [cos_hAngle ha hb hc hne_ab hne_ac, hac, hbc]
  have hcos_pos : 0 < cos θ := by
    rw [hcos_θ]
    exact div_pos (by nlinarith) (mul_pos (sqrt_pos.mpr (by nlinarith)) (sqrt_pos.mpr (by nlinarith)))
  have hcos_sq : cos θ ^ 2 = cosh d ^ 2 * (mink a b - 1) / ((cosh d ^ 2 - 1) * (mink a b + 1)) := by
    rw [hcos_θ, div_pow, mul_pow, sq_sqrt (by nlinarith), sq_sqrt (by nlinarith)]
    have h1 : mink a b ^ 2 - 1 ≠ 0 := by nlinarith
    have h2 : cosh d ^ 2 - 1 ≠ 0 := by nlinarith
    have h3 : mink a b + 1 ≠ 0 := by linarith
    field_simp [h1, h2, h3]; ring
  have hden_pos : 0 < (cosh d ^ 2 - 1) * (mink a b + 1) := mul_pos (by nlinarith) (by linarith)
  have hcos_gt : cos (alpha d) < cos θ := by
    have hca : cos (alpha d) = cosh d / (1 + cosh d) := by
      dsimp [alpha]
      exact cos_arccos (by linarith [div_nonneg (cosh_pos d).le (by positivity : (0 : ℝ) ≤ 1 + cosh d)])
        ((div_le_one (by positivity)).2 (by linarith))
    have hsq_lt : cos (alpha d) ^ 2 < cos θ ^ 2 := by
      rw [hca, hcos_sq, div_pow, div_lt_div_iff₀ (by positivity) hden_pos]
      have hfac : cosh d ^ 2 * (mink a b - 1) * (1 + cosh d) ^ 2 -
          cosh d ^ 2 * ((cosh d ^ 2 - 1) * (mink a b + 1)) =
          2 * cosh d ^ 2 * (1 + cosh d) * (mink a b - cosh d) := by ring
      have hpos : 0 < 2 * cosh d ^ 2 * (1 + cosh d) * (mink a b - cosh d) :=
        mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (cosh_pos d))) (by linarith)) (by linarith)
      linarith
    nlinarith [hcos_pos, show 0 < cos (alpha d) by rw [hca]; positivity]
  have hθ_lt_a : θ < alpha d := by
    by_contra hge; push Not at hge
    have hle := strictAntiOn_cos.antitoneOn ⟨(alpha_pos d).le, by linarith [alpha_lt_pi_div_three hd, pi_pos]⟩
      ⟨hAngle_nonneg _ _ _, hAngle_le_pi _ _ _⟩ hge
    linarith
  have hθ_lt_pi2 : θ < π / 2 := hθ_lt_a.trans (by linarith [alpha_lt_pi_div_three hd, pi_pos])
  have hθ_pos : 0 < θ := (hAngle_of_det3_pos ha hb hc hdet).2.2.2.1
  have hapex : alpha d < hAngle c a b := by
    have hca : cos (alpha d) = cosh d / (1 + cosh d) := by
      dsimp [alpha]
      exact cos_arccos (by linarith [div_nonneg (cosh_pos d).le (by positivity : (0 : ℝ) ≤ 1 + cosh d)])
        ((div_le_one (by positivity)).2 (by linarith))
    have hcos_c : cos (hAngle c a b) = (cosh d ^ 2 - mink a b) / (cosh d ^ 2 - 1) := by
      rw [cos_hAngle hc ha hb hne_ac.symm hne_bc.symm, mink_comm c a, mink_comm c b, hac, hbc,
        mul_self_sqrt (by nlinarith)]
      ring
    have hlt : cos (hAngle c a b) < cos (alpha d) := by
      rw [hcos_c, hca, div_lt_div_iff₀ (by nlinarith) (by linarith)]
      nlinarith
    by_contra hge; push Not at hge
    have hle := strictAntiOn_cos.antitoneOn ⟨hAngle_nonneg _ _ _, hAngle_le_pi _ _ _⟩
      ⟨(alpha_pos d).le, by linarith [alpha_lt_pi_div_three hd, pi_pos]⟩ hge
    linarith
  exact ⟨hθ_pos, hθ_lt_a, hθ_lt_pi2, hcos_sq, hapex⟩

lemma rhombus_eq_angles_implies_alpha4 {a b c : Vec3} {d : ℝ} (hd : 0 < d)
    (ha : isHPoint a) (hb : isHPoint b) (hc : isHPoint c)
    (hac : mink a c = cosh d) (hbc : mink b c = cosh d) (hab : cosh d < mink a b)
    (heq : hAngle c a b = 2 * hAngle a b c) :
    hAngle c a b = alpha4 d := by
  have hc1 : 1 < cosh d := one_lt_cosh_of_pos hd
  have hx1 : 1 < mink a b := hc1.trans hab
  have hne_ab : a ≠ b := fun h => by rw [h, mink_self hb] at hx1; linarith
  have hne_ac : a ≠ c := fun h => by rw [h, mink_self hc] at hac; linarith
  have hne_bc : b ≠ c := fun h => by rw [h, mink_self hc] at hbc; linarith
  have hcos_c : cos (hAngle c a b) = (cosh d ^ 2 - mink a b) / (cosh d ^ 2 - 1) := by
    rw [cos_hAngle hc ha hb hne_ac.symm hne_bc.symm, mink_comm c a, mink_comm c b, hac, hbc,
      mul_self_sqrt (by nlinarith)]
    ring
  have hcos_θ : cos (hAngle a b c) ^ 2 = cosh d ^ 2 * (mink a b - 1) / ((cosh d ^ 2 - 1) * (mink a b + 1)) := by
    rw [cos_hAngle ha hb hc hne_ab hne_ac, hac, hbc, div_pow, mul_pow,
      sq_sqrt (by nlinarith), sq_sqrt (by nlinarith)]
    have h1 : mink a b ^ 2 - 1 ≠ 0 := by nlinarith
    have h2 : cosh d ^ 2 - 1 ≠ 0 := by nlinarith
    have h3 : mink a b + 1 ≠ 0 := by linarith
    field_simp [h1, h2, h3]; ring
  have h2θ : cos (hAngle c a b) = 2 * cos (hAngle a b c) ^ 2 - 1 := by
    rw [heq, cos_two_mul]
  rw [hcos_c, hcos_θ] at h2θ
  have h1 : cosh d ^ 2 - 1 ≠ 0 := by nlinarith
  have h2 : mink a b + 1 ≠ 0 := by linarith
  have hpoly : (mink a b + 1) ^ 2 = (2 * cosh d) ^ 2 := by
    field_simp [h1, h2] at h2θ
    linarith
  have hmink : mink a b = 2 * cosh d - 1 := by nlinarith [cosh_pos d]
  have hcos_fin : cos (hAngle c a b) = (cosh d - 1) / (1 + cosh d) := by
    rw [hcos_c, hmink]
    have h3 : 1 + cosh d ≠ 0 := by linarith
    field_simp [h1, h3]; ring
  have ha4_range : alpha4 d ∈ Icc 0 π := by
    dsimp [alpha4]; exact ⟨arccos_nonneg _, arccos_le_pi _⟩
  apply injOn_cos ⟨hAngle_nonneg _ _ _, hAngle_le_pi _ _ _⟩ ha4_range
  rw [hcos_fin]
  dsimp [alpha4]
  rw [cos_arccos (by linarith [div_nonneg (by linarith : 0 ≤ cosh d - 1) (by linarith : 0 ≤ 1 + cosh d)])
    ((div_le_one (by linarith)).mpr (by linarith))]

/-! ## Module C2: Rhombus crossing, rhombus angles, and face-component charging -/

lemma triOpen_of_dirEdge {n : ℕ} {Q : Fin n → ℝ × ℝ} {t : Fin n × Fin n × Fin n}
    {a b : Fin n} (hab : (a, b) ∈ triDirEdges t) (hne : t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) :
    let c := triOppVert t (a, b)
    (∀ x : ℝ × ℝ, x ∈ triOpen Q t ↔
      0 < orient (Q a) (Q b) x ∧ 0 < orient (Q b) (Q c) x ∧ 0 < orient (Q c) (Q a) x) ∧
    orient (Q a) (Q b) (Q c) = orient (Q t.1) (Q t.2.1) (Q t.2.2) ∧
    triEdges t = {mkEdge a b, mkEdge b c, mkEdge c a} ∧
    triDirEdges t = {(a, b), (b, c), (c, a)} ∧
    ({t.1, t.2.1, t.2.2} : Finset (Fin n)) = {a, b, c} ∧
    a ≠ b ∧ b ≠ c ∧ c ≠ a := by
  intro c
  obtain ⟨h12, h13, h23⟩ := hne
  have he12 : (t.1, t.2.1) ≠ (t.2.1, t.2.2) := fun h => h12 (Prod.mk.inj h).1
  have he13 : (t.1, t.2.1) ≠ (t.2.2, t.1) := fun h => h13 (Prod.mk.inj h).1
  have he23 : (t.2.1, t.2.2) ≠ (t.2.2, t.1) := fun h => h23 (Prod.mk.inj h).1
  dsimp [triDirEdges] at hab; simp only [Finset.mem_insert, Finset.mem_singleton] at hab
  rcases hab with h | h | h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hc : c = t.2.2 := by simp [c, triOppVert]
    rw [hc]
    refine ⟨fun x => ?_, rfl, rfl, rfl, rfl, h12, h23, h13.symm⟩
    simp only [triOpen, Set.mem_ofPred_eq]
    rw [show orient x (Q t.2.1) (Q t.2.2) = orient (Q t.2.1) (Q t.2.2) x from orient_cyc _ _ _,
        show orient (Q t.1) x (Q t.2.2) = orient (Q t.2.2) (Q t.1) x from (orient_cyc _ _ _).symm]
    tauto
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hc : c = t.1 := by simp [c, triOppVert, he12.symm]
    rw [hc]
    refine ⟨fun x => ?_, (orient_cyc _ _ _).symm, ?_, ?_, ?_, h23, h13.symm, h12⟩
    · simp only [triOpen, Set.mem_ofPred_eq]
      rw [show orient x (Q t.2.1) (Q t.2.2) = orient (Q t.2.1) (Q t.2.2) x from orient_cyc _ _ _,
          show orient (Q t.1) x (Q t.2.2) = orient (Q t.2.2) (Q t.1) x from (orient_cyc _ _ _).symm]
      try tauto
    · dsimp [triEdges]; ext e; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · dsimp [triDirEdges]; ext e; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hc : c = t.2.1 := by simp [c, triOppVert, he13.symm, he23.symm]
    rw [hc]
    refine ⟨fun x => ?_, orient_cyc _ _ _, ?_, ?_, ?_, h13.symm, h12, h23⟩
    · simp only [triOpen, Set.mem_ofPred_eq]
      rw [show orient x (Q t.2.1) (Q t.2.2) = orient (Q t.2.1) (Q t.2.2) x from orient_cyc _ _ _,
          show orient (Q t.1) x (Q t.2.2) = orient (Q t.2.2) (Q t.1) x from (orient_cyc _ _ _).symm]
      try tauto
    · dsimp [triEdges]; ext e; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · dsimp [triDirEdges]; ext e; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

lemma rhombus_diag_cross_not_edge {n : ℕ} {Q : Fin n → ℝ × ℝ} (D : ValidTri Q)
    {t1 t2 : Fin n × Fin n × Fin n} (ht1 : t1 ∈ D.tris) (ht2 : t2 ∈ D.tris)
    {a b : Fin n} (he1 : (a, b) ∈ triDirEdges t1) (he2 : (b, a) ∈ triDirEdges t2)
    (hor_a : 0 < orient (Q (triOppVert t2 (b, a))) (Q (triOppVert t1 (a, b))) (Q a))
    (hor_b : 0 < orient (Q (triOppVert t1 (a, b))) (Q (triOppVert t2 (b, a))) (Q b)) :
    mkEdge (triOppVert t1 (a, b)) (triOppVert t2 (b, a)) ∉ edgesOf D.tris := by
  set c := triOppVert t1 (a, b)
  set d' := triOppVert t2 (b, a)
  have hsp1 := triOpen_of_dirEdge (Q := Q) he1 (tri_verts_ne ht1)
  have hsp2 := triOpen_of_dirEdge (Q := Q) he2 (tri_verts_ne ht2)
  have hu1 : 0 < orient (Q a) (Q b) (Q c) := by rw [hsp1.2.1]; exact (D.canon t1 ht1).2.2
  have hu2 : 0 < orient (Q b) (Q a) (Q d') := by rw [hsp2.2.1]; exact (D.canon t2 ht2).2.2
  have hsum_eq : orient (Q c) (Q d') (Q b) + orient (Q d') (Q c) (Q a) =
      orient (Q a) (Q b) (Q c) + orient (Q b) (Q a) (Q d') := by dsimp [orient]; ring
  set S := orient (Q c) (Q d') (Q b) + orient (Q d') (Q c) (Q a)
  have hS_pos : 0 < S := by linarith
  set s := orient (Q d') (Q c) (Q a) / S
  set r := orient (Q a) (Q b) (Q c) / S
  have hs0 : 0 < s := div_pos hor_a hS_pos
  have hs1 : s < 1 := (div_lt_one hS_pos).mpr (by linarith)
  have hr0 : 0 < r := div_pos hu1 hS_pos
  have hr1 : r < 1 := (div_lt_one hS_pos).mpr (by linarith)
  let x : ℝ × ℝ := ((1 - s) * (Q a).1 + s * (Q b).1, (1 - s) * (Q a).2 + s * (Q b).2)
  have hx_alt : x = ((1 - r) * (Q c).1 + r * (Q d').1, (1 - r) * (Q c).2 + r * (Q d').2) := by
    apply Prod.ext <;> (dsimp [x, s, r]; field_simp [hS_pos.ne']; dsimp [S, orient]; ring)
  let x' : ℝ × ℝ := ((1 / 2) * x.1 + (1 / 2) * (Q c).1, (1 / 2) * x.2 + (1 / 2) * (Q c).2)
  have hx'_ab : 0 < orient (Q a) (Q b) x' := by
    have hval : orient (Q a) (Q b) x' = orient (Q a) (Q b) (Q c) / 2 := by
      dsimp [x', x, orient]; ring
    rw [hval]; linarith
  have hx'_bc : 0 < orient (Q b) (Q c) x' := by
    have hval : orient (Q b) (Q c) x' = (1 - s) * orient (Q a) (Q b) (Q c) / 2 := by
      dsimp [x', x, orient]; ring
    rw [hval]; exact div_pos (mul_pos (by linarith) hu1) (by norm_num)
  have hx'_ca : 0 < orient (Q c) (Q a) x' := by
    have hval : orient (Q c) (Q a) x' = s * orient (Q a) (Q b) (Q c) / 2 := by
      dsimp [x', x, orient]; ring
    rw [hval]; exact div_pos (mul_pos hs0 hu1) (by norm_num)
  have hx'_cd : x' = ((1 - r / 2) * (Q c).1 + (r / 2) * (Q d').1, (1 - r / 2) * (Q c).2 + (r / 2) * (Q d').2) := by
    have hx1 := congrArg Prod.fst hx_alt
    have hx2 := congrArg Prod.snd hx_alt
    exact Prod.ext (by dsimp [x']; rw [hx1]; ring) (by dsimp [x']; rw [hx2]; ring)
  -- Assume for contradiction mkEdge c d' ∈ edgesOf D.tris
  intro hmem
  obtain ⟨t3, ht3, het3⟩ := Finset.mem_biUnion.mp hmem
  have hdir3 : (c, d') ∈ triDirEdges t3 ∨ (d', c) ∈ triDirEdges t3 := by
    dsimp [triEdges] at het3; simp only [Finset.mem_insert, Finset.mem_singleton] at het3
    dsimp [triDirEdges]; simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases het3 with h | h | h <;> rw [mkEdge_eq_iff] at h <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; left; exact Prod.ext h1 h2
    · right; left; exact Prod.ext h2 h1
    · left; right; left; exact Prod.ext h1 h2
    · right; right; left; exact Prod.ext h2 h1
    · left; right; right; exact Prod.ext h1 h2
    · right; right; right; exact Prod.ext h2 h1
  -- Find a point y in triOpen Q t1 ∩ triOpen Q t3
  have hcommon : ∃ y : ℝ × ℝ, y ∈ triOpen Q t1 ∧ y ∈ triOpen Q t3 := by
    have hpert : ∀ (u v : Fin n), (u, v) ∈ triDirEdges t3 →
        (∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ x' = ((1 - lam) * (Q u).1 + lam * (Q v).1, (1 - lam) * (Q u).2 + lam * (Q v).2)) →
        ∃ y : ℝ × ℝ, y ∈ triOpen Q t1 ∧ y ∈ triOpen Q t3 := by
      intro u v huv ⟨lam, hlam0, hlam1, hx'uv⟩
      set w := triOppVert t3 (u, v)
      have hsp3 := triOpen_of_dirEdge (Q := Q) huv (tri_verts_ne ht3)
      have hor3 : 0 < orient (Q u) (Q v) (Q w) := by rw [hsp3.2.1]; exact (D.canon t3 ht3).2.2
      set m := min (orient (Q a) (Q b) x') (min (orient (Q b) (Q c) x') (orient (Q c) (Q a) x'))
      have hm_pos : 0 < m := lt_min hx'_ab (lt_min hx'_bc hx'_ca)
      set M := 1 + |orient (Q a) (Q b) (Q w)| + |orient (Q b) (Q c) (Q w)| + |orient (Q c) (Q a) (Q w)|
      have hM_pos : 0 < M := by positivity
      set η := m / (2 * (m + M))
      have hη0 : 0 < η := div_pos hm_pos (by linarith)
      have hη1 : η < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have hη_bound : ∀ (p1 p2 : ℝ × ℝ), m ≤ orient p1 p2 x' → |orient p1 p2 (Q w)| ≤ M →
          0 < (1 - η) * orient p1 p2 x' + η * orient p1 p2 (Q w) := fun p1 p2 h1 h2 => by
        have h3 : -M ≤ orient p1 p2 (Q w) := by linarith [(abs_le.mp h2).1]
        have h4 : η * (m + M) = m / 2 := by dsimp [η]; field_simp [(by linarith : m + M ≠ 0)]
        nlinarith
      let y : ℝ × ℝ := ((1 - η) * x'.1 + η * (Q w).1, (1 - η) * x'.2 + η * (Q w).2)
      refine ⟨y, (hsp1.1 y).mpr ⟨?_, ?_, ?_⟩, (hsp3.1 y).mpr ⟨?_, ?_, ?_⟩⟩
      · have hlin : orient (Q a) (Q b) y = (1 - η) * orient (Q a) (Q b) x' + η * orient (Q a) (Q b) (Q w) := by
          dsimp [y, orient]; ring
        rw [hlin]; exact hη_bound (Q a) (Q b) (min_le_left _ _) (by dsimp [M]; linarith [abs_nonneg (orient (Q b) (Q c) (Q w)), abs_nonneg (orient (Q c) (Q a) (Q w))])
      · have hlin : orient (Q b) (Q c) y = (1 - η) * orient (Q b) (Q c) x' + η * orient (Q b) (Q c) (Q w) := by
          dsimp [y, orient]; ring
        rw [hlin]; exact hη_bound (Q b) (Q c) ((min_le_right _ _).trans (min_le_left _ _))
          (by dsimp [M]; linarith [abs_nonneg (orient (Q a) (Q b) (Q w)), abs_nonneg (orient (Q c) (Q a) (Q w))])
      · have hlin : orient (Q c) (Q a) y = (1 - η) * orient (Q c) (Q a) x' + η * orient (Q c) (Q a) (Q w) := by
          dsimp [y, orient]; ring
        rw [hlin]; exact hη_bound (Q c) (Q a) ((min_le_right _ _).trans (min_le_right _ _))
          (by dsimp [M]; linarith [abs_nonneg (orient (Q a) (Q b) (Q w)), abs_nonneg (orient (Q b) (Q c) (Q w))])
      · have hx1 := congrArg Prod.fst hx'uv; have hx2 := congrArg Prod.snd hx'uv
        have hval : orient (Q u) (Q v) y = η * orient (Q u) (Q v) (Q w) := by
          dsimp [y, orient]; rw [hx1, hx2]; ring
        rw [hval]; exact mul_pos hη0 hor3
      · have hx1 := congrArg Prod.fst hx'uv; have hx2 := congrArg Prod.snd hx'uv
        have hval : orient (Q v) (Q w) y = (1 - η) * (1 - lam) * orient (Q u) (Q v) (Q w) := by
          dsimp [y, orient]; rw [hx1, hx2]; ring
        rw [hval]; exact mul_pos (mul_pos (by linarith) (by linarith)) hor3
      · have hx1 := congrArg Prod.fst hx'uv; have hx2 := congrArg Prod.snd hx'uv
        have hval : orient (Q w) (Q u) y = (1 - η) * lam * orient (Q u) (Q v) (Q w) := by
          dsimp [y, orient]; rw [hx1, hx2]; ring
        rw [hval]; exact mul_pos (mul_pos (by linarith) hlam0) hor3
    rcases hdir3 with h3 | h3
    · exact hpert c d' h3 ⟨r / 2, by linarith, by linarith, hx'_cd⟩
    · exact hpert d' c h3 ⟨1 - r / 2, by linarith, by linarith, by
        rw [hx'_cd]; apply Prod.ext <;> ring⟩
  obtain ⟨y, hy1, hy3⟩ := hcommon
  have ht13 : t1 = t3 := by
    by_contra hne
    exact Set.disjoint_left.mp (D.disjoint_open t1 ht1 t3 ht3 hne) hy1 hy3
  subst ht13
  rw [hsp1.2.2.1] at het3
  simp only [Finset.mem_insert, Finset.mem_singleton] at het3
  have hd'_ne_c : d' ≠ c := fun h => by
    rw [h] at hu2
    have hneg : orient (Q b) (Q a) (Q c) = -orient (Q a) (Q b) (Q c) := by dsimp [orient]; ring
    linarith
  have hd'_ne_a : d' ≠ a := hsp2.2.2.2.2.2.2.1.symm
  have hd'_ne_b : d' ≠ b := hsp2.2.2.2.2.2.2.2
  rcases het3 with h | h | h <;> rw [mkEdge_eq_iff] at h <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hd'_ne_b h2
  · exact hd'_ne_a h2
  · exact hd'_ne_c h2
  · exact hd'_ne_b h2
  · exact hd'_ne_a h2
  · exact hd'_ne_c h2

lemma hAngle_double_add {u v w z : Vec3} (hu : isHPoint u) (hv : isHPoint v) (hw : isHPoint w) (hz : isHPoint z)
    (hdet1 : 0 < det3 u v w) (hdet2 : 0 < det3 u w z)
    (heq : hAngle u v w = hAngle u w z) (hlt : hAngle u v w < π / 2) :
    0 < det3 u v z ∧ hAngle u v z = 2 * hAngle u v w := by
  have h1 := hAngle_of_det3_pos hu hv hw hdet1
  have h2 := hAngle_of_det3_pos hu hw hz hdet2
  set θ := hAngle u v w
  have hθ0 : 0 < θ := h1.2.2.2.1
  have hprod : hDir u z / (‖hDir u z‖ : ℂ) = Complex.exp (↑(2 * θ) * Complex.I) * (hDir u v / (‖hDir u v‖ : ℂ)) := by
    rw [h2.2.2.2.2.2.2, ← heq, h1.2.2.2.2.2.2, ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hnv : (‖hDir u v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h1.1)
  have hnz : (‖hDir u z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h2.2.1)
  have hdiv : hDir u z / hDir u v = ((‖hDir u z‖ / ‖hDir u v‖ : ℝ) : ℂ) * Complex.exp (↑(2 * θ) * Complex.I) := by
    calc hDir u z / hDir u v
        = ((‖hDir u z‖ / ‖hDir u v‖ : ℝ) : ℂ) * ((hDir u z / (‖hDir u z‖ : ℂ)) / (hDir u v / (‖hDir u v‖ : ℂ))) := by
          push_cast; field_simp [h1.1, hnv, hnz]
      _ = ((‖hDir u z‖ / ‖hDir u v‖ : ℝ) : ℂ) * Complex.exp (↑(2 * θ) * Complex.I) := by
          rw [hprod, mul_div_cancel_right₀ _ (div_ne_zero h1.1 hnv)]
  have hs_pos : 0 < ‖hDir u z‖ / ‖hDir u v‖ :=
    div_pos (norm_pos_iff.mpr h2.2.1) (norm_pos_iff.mpr h1.1)
  have harg : (hDir u z / hDir u v).arg = 2 * θ := by
    rw [hdiv, Complex.arg_real_mul _ hs_pos]
    have hp := Complex.norm_mul_exp_arg_mul_I (Complex.exp (↑(2 * θ) * Complex.I))
    rw [Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_mul] at hp
    exact eq_of_exp_eq_of_abs_lt hp
      (by linarith [Complex.neg_pi_lt_arg (Complex.exp (↑(2 * θ) * Complex.I)), pi_pos])
      (by linarith [Complex.arg_le_pi (Complex.exp (↑(2 * θ) * Complex.I)), pi_pos])
  have hang : hAngle u v z = 2 * θ := by
    dsimp [hAngle]; rw [harg, abs_of_pos (by linarith)]
  have hsin : 0 < sin (2 * θ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have him : 0 < (hDir u z / hDir u v).im := by
    rw [hdiv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
    exact mul_pos hs_pos hsin
  have hcross : 0 < (hDir u v).re * (hDir u z).im - (hDir u v).im * (hDir u z).re := by
    rw [Complex.div_im] at him
    have hns : 0 < Complex.normSq (hDir u v) := Complex.normSq_pos.mpr h1.1
    have hnum : (hDir u z).im * (hDir u v).re - (hDir u z).re * (hDir u v).im =
        (hDir u v).re * (hDir u z).im - (hDir u v).im * (hDir u z).re := by ring
    rw [← sub_div, hnum] at him
    exact (div_pos_iff_of_pos_right hns).mp him
  have hdet_eq : (hDir u v).re * (hDir u z).im - (hDir u v).im * (hDir u z).re = det3 u v z := by
    have hdb := det3_boost hu u v z; rw [boost_self hu] at hdb
    dsimp [hDir]; dsimp [det3] at hdb ⊢; linarith
  exact ⟨by linarith, hang⟩

lemma rhombus_angle_facts {a b c d' : Vec3} {d : ℝ} (hd : 0 < d)
    (ha : isHPoint a) (hb : isHPoint b) (hc : isHPoint c) (hd' : isHPoint d')
    (hdet1 : 0 < det3 a b c) (hdet2 : 0 < det3 b a d')
    (hac : mink a c = cosh d) (hbc : mink b c = cosh d)
    (had' : mink a d' = cosh d) (hbd' : mink b d' = cosh d)
    (hab : cosh d < mink a b) :
    0 < det3 d' c a ∧ 0 < det3 c d' b ∧
    hAngle a d' b = hAngle a b c ∧
    hAngle b c a = hAngle a b c ∧
    hAngle b a d' = hAngle a b c ∧
    hAngle d' b a = hAngle c a b ∧
    (cosh d < mink c d' →
      alpha d < hAngle c a b ∧ hAngle c a b < 2 * alpha d ∧
      alpha d < 2 * hAngle a b c ∧ 2 * hAngle a b c < 2 * alpha d) := by
  have hc1 : 1 < cosh d := one_lt_cosh_of_pos hd
  have hx1 : 1 < mink a b := hc1.trans hab
  have hne_ab : a ≠ b := fun h => by rw [h, mink_self hb] at hx1; linarith
  have hne_ac : a ≠ c := fun h => by rw [h, mink_self hc] at hac; linarith
  have hne_bc : b ≠ c := fun h => by rw [h, mink_self hc] at hbc; linarith
  have hne_ad' : a ≠ d' := fun h => by rw [h, mink_self hd'] at had'; linarith
  have hne_bd' : b ≠ d' := fun h => by rw [h, mink_self hd'] at hbd'; linarith
  have hEq1 : hAngle a d' b = hAngle a b c := by
    apply injOn_cos ⟨hAngle_nonneg _ _ _, hAngle_le_pi _ _ _⟩ ⟨hAngle_nonneg _ _ _, hAngle_le_pi _ _ _⟩
    rw [cos_hAngle ha hd' hb hne_ad' hne_ab, cos_hAngle ha hb hc hne_ab hne_ac,
      hac, hbc, had', mink_comm d' b, hbd']; ring
  have hEq2 : hAngle b c a = hAngle a b c := by
    apply injOn_cos ⟨hAngle_nonneg _ _ _, hAngle_le_pi _ _ _⟩ ⟨hAngle_nonneg _ _ _, hAngle_le_pi _ _ _⟩
    rw [cos_hAngle hb hc ha hne_bc hne_ab.symm, cos_hAngle ha hb hc hne_ab hne_ac,
      mink_comm c a, mink_comm b a, hac, hbc]; ring
  have hEq3 : hAngle b a d' = hAngle a b c := by
    apply injOn_cos ⟨hAngle_nonneg _ _ _, hAngle_le_pi _ _ _⟩ ⟨hAngle_nonneg _ _ _, hAngle_le_pi _ _ _⟩
    rw [cos_hAngle hb ha hd' hne_ab.symm hne_bd', cos_hAngle ha hb hc hne_ab hne_ac,
      mink_comm b a, hac, hbc, had', hbd']
  have hEq4 : hAngle d' b a = hAngle c a b := by
    apply injOn_cos ⟨hAngle_nonneg _ _ _, hAngle_le_pi _ _ _⟩ ⟨hAngle_nonneg _ _ _, hAngle_le_pi _ _ _⟩
    rw [cos_hAngle hd' hb ha hne_bd'.symm hne_ad'.symm, cos_hAngle hc ha hb hne_ac.symm hne_bc.symm,
      mink_comm d' b, mink_comm d' a, mink_comm c a, mink_comm c b, mink_comm b a, hac, hbc, had', hbd']
  have hiso1 := isosceles_base_angle_bounds hd ha hb hc hdet1 hac hbc hab
  have hdet_adb : 0 < det3 a d' b := by rw [← det3_cyc]; exact hdet2
  have hda := hAngle_double_add ha hd' hb hc hdet_adb hdet1 hEq1 (by rw [hEq1]; exact hiso1.2.2.1)
  have hdet_dca : 0 < det3 d' c a := by rw [← det3_cyc]; exact hda.1
  have hdet_bca : 0 < det3 b c a := by rw [← det3_cyc]; exact hdet1
  have hdb := hAngle_double_add hb hc ha hd' hdet_bca hdet2 (by rw [hEq2, hEq3]) (by rw [hEq2]; exact hiso1.2.2.1)
  have hdet_cdb : 0 < det3 c d' b := by rw [← det3_cyc]; exact hdb.1
  refine ⟨hdet_dca, hdet_cdb, hEq1, hEq2, hEq3, hEq4, fun hcd => ?_⟩
  have hdet_cad' : 0 < det3 c a d' := by rw [← det3_cyc]; exact hdet_dca
  have hne_cd' : c ≠ d' := fun h => by rw [h, mink_self hd'] at hcd; linarith
  have hiso2 := isosceles_base_angle_bounds hd hc hd' hb hdet_cdb (mink_comm c b ▸ hbc) (mink_comm d' b ▸ hbd') hcd
  have hEq5 : hAngle c a d' = hAngle c d' b := by
    apply injOn_cos ⟨hAngle_nonneg _ _ _, hAngle_le_pi _ _ _⟩ ⟨hAngle_nonneg _ _ _, hAngle_le_pi _ _ _⟩
    rw [cos_hAngle hc ha hd' hne_ac.symm hne_cd', cos_hAngle hc hd' hb hne_cd' hne_bc.symm,
      mink_comm c a, mink_comm c b, mink_comm d' b, hac, hbc, had', hbd']; ring
  have hdc := hAngle_double_add hc ha hd' hb hdet_cad' hdet_cdb hEq5 (by rw [hEq5]; exact hiso2.2.2.1)
  have hiso3 := isosceles_base_angle_bounds hd hd' hc ha hdet_dca (mink_comm d' a ▸ had') (mink_comm c a ▸ hac) (mink_comm d' c ▸ hcd)
  have hphi2_eq : hAngle a d' c = 2 * hAngle a b c := by rw [hda.2, hEq1]
  refine ⟨hiso1.2.2.2.2, by rw [hdc.2, hEq5]; linarith [hiso2.2.1],
    by rw [← hphi2_eq]; exact hiso3.2.2.2.2, by linarith [hiso1.2.1]⟩

def diagAdj {n : ℕ} (Tin : Finset (Fin n × Fin n × Fin n)) (EG : Finset (Fin n × Fin n))
    (t1 t2 : Fin n × Fin n × Fin n) : Prop :=
  t1 ∈ Tin ∧ t2 ∈ Tin ∧ ∃ e : Fin n × Fin n,
    e ∈ triDirEdges t1 ∧ (e.2, e.1) ∈ triDirEdges t2 ∧ mkEdge e.1 e.2 ∉ EG

lemma diagAdj_symm {n : ℕ} {Tin : Finset (Fin n × Fin n × Fin n)} {EG : Finset (Fin n × Fin n)}
    {t1 t2 : Fin n × Fin n × Fin n} (h : diagAdj Tin EG t1 t2) : diagAdj Tin EG t2 t1 := by
  obtain ⟨h1, h2, e, he1, he2, hne⟩ := h
  exact ⟨h2, h1, (e.2, e.1), he2, he1, by rwa [mkEdge_symm]⟩

lemma diagReach_symm {n : ℕ} {Tin : Finset (Fin n × Fin n × Fin n)} {EG : Finset (Fin n × Fin n)}
    {t1 t2 : Fin n × Fin n × Fin n} (h : Relation.ReflTransGen (diagAdj Tin EG) t1 t2) :
    Relation.ReflTransGen (diagAdj Tin EG) t2 t1 := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (diagAdj_symm hstep) ih

lemma refTrans_exit {α : Type*} {R : α → α → Prop} {S : Finset α} {a b : α}
    (h : Relation.ReflTransGen R a b) (ha : a ∈ S) (hb : b ∉ S) :
    ∃ x ∈ S, ∃ y, y ∉ S ∧ R x y := by
  induction h with
  | refl => exact absurd ha hb
  | tail hab hstep ih =>
    rename_i mid y
    by_cases hmid : mid ∈ S
    · exact ⟨mid, hmid, y, hb, hstep⟩
    · exact ih hmid

def vertsOf {n : ℕ} (C : Finset (Fin n × Fin n × Fin n)) : Finset (Fin n) :=
  C.biUnion (fun t => {t.1, t.2.1, t.2.2})


/-- Helper: number of contact edges with both endpoints in a subset S equals edgesG on the induced Fin S.card config. -/
lemma edgesG_subset_card {n : ℕ} {d : ℝ} {p : Fin n → Vec3} (S : Finset (Fin n)) :
    let e := S.equivFin
    let pS : Fin S.card → Vec3 := fun i => p (e.symm i).1
    (edgesG p d |>.filter (fun xy => xy.1 ∈ S ∧ xy.2 ∈ S)).card = (edgesG pS d).card := by
  classical
  intro e pS
  refine Finset.card_bij (fun xy hxy =>
      mkEdge (e ⟨xy.1, (Finset.mem_filter.mp hxy).2.1⟩) (e ⟨xy.2, (Finset.mem_filter.mp hxy).2.2⟩))
    ?_ ?_ ?_
  · intro xy hxy
    have hG := mem_edgesG.mp (Finset.mem_filter.mp hxy).1
    rw [mkEdge_mem_edgesG]
    refine ⟨?_, ?_⟩
    · intro heq; have := e.injective heq
      exact hG.1.ne (congrArg Subtype.val this)
    · dsimp [pS]; simp only [Equiv.symm_apply_apply]; exact hG.2
  · intro xy1 h1 xy2 h2 heq
    have hG1 := mem_edgesG.mp (Finset.mem_filter.mp h1).1
    have hG2 := mem_edgesG.mp (Finset.mem_filter.mp h2).1
    rw [mkEdge_eq_iff] at heq
    rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Prod.ext (congrArg Subtype.val (e.injective ha)) (congrArg Subtype.val (e.injective hb))
    · exfalso
      have h1a : xy1.1 = xy2.2 := congrArg Subtype.val (e.injective ha)
      have h1b : xy1.2 = xy2.1 := congrArg Subtype.val (e.injective hb)
      have hlt2 := hG2.1; rw [← h1a, ← h1b] at hlt2
      exact lt_asymm hG1.1 hlt2
  · intro ab hab
    have hG := mem_edgesG.mp hab
    let u := (e.symm ab.1).1
    let v := (e.symm ab.2).1
    have hu : u ∈ S := (e.symm ab.1).2
    have hv : v ∈ S := (e.symm ab.2).2
    have huv : u ≠ v := fun h => hG.1.ne (e.symm.injective (Subtype.ext h))
    refine ⟨mkEdge u v, Finset.mem_filter.mpr ⟨mkEdge_mem_edgesG.mpr ⟨huv, hG.2⟩, ?_⟩, ?_⟩
    · dsimp [mkEdge]; split_ifs
      · exact ⟨hu, hv⟩
      · exact ⟨hv, hu⟩
    · have hmk : mkEdge ab.1 ab.2 = ab := by dsimp [mkEdge]; simp [hG.1.le]
      trans mkEdge ab.1 ab.2
      · by_cases h1 : u ≤ v
        · have hmuv : mkEdge u v = (u, v) := by dsimp [mkEdge]; simp [h1]
          have h1' : e ⟨(mkEdge u v).1, by rw [hmuv]; exact hu⟩ = ab.1 := by
            have : (⟨(mkEdge u v).1, by rw [hmuv]; exact hu⟩ : S) = e.symm ab.1 := Subtype.ext (by simp [hmuv, u])
            rw [this, e.apply_symm_apply]
          have h2' : e ⟨(mkEdge u v).2, by rw [hmuv]; exact hv⟩ = ab.2 := by
            have : (⟨(mkEdge u v).2, by rw [hmuv]; exact hv⟩ : S) = e.symm ab.2 := Subtype.ext (by simp [hmuv, v])
            rw [this, e.apply_symm_apply]
          exact congrArg₂ mkEdge h1' h2'
        · have hmuv : mkEdge u v = (v, u) := by dsimp [mkEdge]; simp [h1]
          have h1' : e ⟨(mkEdge u v).1, by rw [hmuv]; exact hv⟩ = ab.2 := by
            have : (⟨(mkEdge u v).1, by rw [hmuv]; exact hv⟩ : S) = e.symm ab.2 := Subtype.ext (by simp [hmuv, v])
            rw [this, e.apply_symm_apply]
          have h2' : e ⟨(mkEdge u v).2, by rw [hmuv]; exact hu⟩ = ab.1 := by
            have : (⟨(mkEdge u v).2, by rw [hmuv]; exact hu⟩ : S) = e.symm ab.1 := Subtype.ext (by simp [hmuv, u])
            rw [this, e.apply_symm_apply]
          rw [congrArg₂ mkEdge h1' h2', mkEdge_symm]
      · exact hmk



/-! ## Part 6E: Triangle-square band boundary-pair savings, face decomposition, and H2 proof -/

lemma diskEdgeArea_le_mink {a b : Vec3} (ha : isHPoint a) (hb : isHPoint b) :
    diskEdgeArea (toDisk a ha) (toDisk b hb) ≤ 2 * arctan (sqrt ((mink a b - 1) / 2)) := by
  have h1 := (le_abs_self _).trans (OMA.R_arxiv_2512_24832_R1.disk_edge (toDisk a ha) (toDisk b hb))
  have hdist : cosh (hyperbolicDistance (toDisk a ha) (toDisk b hb)) = mink a b := by
    rw [hyperbolicDistance_fromDisk, fromDisk_toDisk ha, fromDisk_toDisk hb,
      cosh_arcosh (mink_ge_one ha hb)]
  rwa [hdist] at h1

set_option maxHeartbeats 800000 in
/-- At a purely triangular boundary vertex with interior angle k * alpha(d) (1 <= k <= 6),
the sum of Stokes edge contributions of the two incident boundary edges is at most 14614/10000. -/
lemma boundary_pair_area_bound {d : ℝ} (hd1 : 76217 / 100000 ≤ d) (hd2 : d ≤ 76218 / 100000)
    {u v w : Vec3} (hu : isHPoint u) (hv : isHPoint v) (hw : isHPoint w)
    (huv : mink u v = cosh d) (hvw : mink v w = cosh d)
    {k : ℕ} (hk1 : 1 ≤ k) (hk6 : k ≤ 6)
    (hrot : hDir v u / (‖hDir v u‖ : ℂ) =
      Complex.exp (↑((k : ℝ) * alpha d) * Complex.I) * (hDir v w / (‖hDir v w‖ : ℂ))) :
    diskEdgeArea (toDisk u hu) (toDisk v hv) + diskEdgeArea (toDisk v hv) (toDisk w hw) ≤
      14614 / 10000 := by
  set c := cosh d
  set θ := (k : ℝ) * alpha d
  have hd0 : 0 < d := by linarith
  have hc1 : 1 < c := one_lt_cosh_of_pos hd0
  obtain ⟨hc_lo, hc_hi⟩ := cosh_band_bounds hd1 hd2
  obtain ⟨hca_eq, _, _⟩ := cos_alpha_band hd1 hd2
  obtain ⟨ha_lo, ha_hi⟩ := alpha_band_bounds hd1 hd2
  obtain ⟨hck1, hck2, hck3, hck4, hck5, hck6⟩ := cos_k_alpha_bounds hd1 hd2
  obtain ⟨hat1, hat2, hat3, hat4, hat5, hat6⟩ := arctan_k_bounds
  have hpi1 : (31415 / 10000 : ℝ) < π := by linarith [pi_gt_d4]
  have hpi2 : π < 31416 / 10000 := by linarith [pi_lt_d4]
  have hvu : v ≠ u := fun h => by rw [h, mink_self hu] at huv; linarith
  have hvw_ne : v ≠ w := fun h => by rw [h, mink_self hw] at hvw; linarith
  have hnw : ‖hDir v w‖ = sqrt (c ^ 2 - 1) := by
    rw [Complex.norm_def, hDir_normSq hv hw, hvw]
  have hnu : ‖hDir v u‖ = sqrt (c ^ 2 - 1) := by
    rw [Complex.norm_def, hDir_normSq hv hu, mink_comm, huv]
  have hsq_pos : 0 < sqrt (c ^ 2 - 1) := sqrt_pos.mpr (by nlinarith)
  have hsq_ne : (sqrt (c ^ 2 - 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq_pos.ne'
  have hdir_eq : hDir v u = Complex.exp (↑θ * Complex.I) * hDir v w := by
    rw [hnu, hnw] at hrot
    have h1 := congrArg (fun z => (sqrt (c ^ 2 - 1) : ℂ) * z) hrot
    rw [mul_div_cancel₀ _ hsq_ne] at h1
    calc hDir v u
        = (sqrt (c ^ 2 - 1) : ℂ) * (Complex.exp (↑θ * Complex.I) * (hDir v w / (sqrt (c ^ 2 - 1) : ℂ))) := h1
      _ = Complex.exp (↑θ * Complex.I) * ((sqrt (c ^ 2 - 1) : ℂ) * (hDir v w / (sqrt (c ^ 2 - 1) : ℂ))) := by ring
      _ = Complex.exp (↑θ * Complex.I) * hDir v w := by rw [mul_div_cancel₀ _ hsq_ne]
  set bw := boost v w
  set bu := boost v u
  have hbu_re : bu.x = cos θ * bw.x - sin θ * bw.y := by
    have h := congrArg Complex.re hdir_eq
    simp only [hDir, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at h
    exact h
  have hbu_im : bu.y = sin θ * bw.x + cos θ * bw.y := by
    have h := congrArg Complex.im hdir_eq
    simp only [hDir, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at h
    linarith
  have hbw_sq : bw.x ^ 2 + bw.y ^ 2 = c ^ 2 - 1 := by
    have hb := isHPoint_boost hv hw
    have ht : bw.t = c := hvw
    have h2 := hb.2
    rw [ht] at h2
    linarith
  have hmink_uw : mink u w = c ^ 2 - (c ^ 2 - 1) * cos θ := by
    have hm := mink_boost hv w u
    have htw : bw.t = c := hvw
    have htu : bu.t = c := by change mink v u = c; rw [mink_comm]; exact huv
    rw [mink_comm u w, ← hm]
    change bw.t * bu.t - bw.x * bu.x - bw.y * bu.y = c ^ 2 - (c ^ 2 - 1) * cos θ
    rw [htw, htu, hbu_re, hbu_im]
    linear_combination -cos θ * hbw_sq
  have hdet_vwu : det3 v w u = (c ^ 2 - 1) * sin θ := by
    have hd := det3_boost hv v w u
    rw [boost_self hv] at hd
    rw [← hd]
    change 1 * (bw.x * bu.y - bw.y * bu.x) - 0 * (bw.t * bu.y - bw.y * bu.t) +
      0 * (bw.t * bu.x - bw.x * bu.t) = (c ^ 2 - 1) * sin θ
    rw [hbu_re, hbu_im]
    linear_combination sin θ * hbw_sq
  have hc2_pos : 0 < c ^ 2 - 1 := by nlinarith
  have hc2_hi : c ^ 2 - 1 < (1304797 / 1000000 : ℝ) ^ 2 - 1 := by nlinarith
  -- Helper for reflex cases (k = 4, 5, 6): sin θ < 0 ⇒ pair < diskEdgeArea u w ≤ 2 * arctan y
  have hneg_case : ∀ {y a : ℝ}, sin θ < 0 → 0 ≤ y → (mink u w - 1) / 2 ≤ y ^ 2 →
      arctan y ≤ a → 2 * a ≤ 14614 / 10000 →
      diskEdgeArea (toDisk u hu) (toDisk v hv) + diskEdgeArea (toDisk v hv) (toDisk w hw) ≤ 14614 / 10000 := by
    intro y a hsin_neg hy0 hy_sq hy_at ha_bd
    have hdet_vuw : 0 < det3 v u w := by
      have h1 : det3 v u w = -det3 v w u := by dsimp [det3]; ring
      have h2 : det3 v w u < 0 := by rw [hdet_vwu]; exact mul_neg_of_pos_of_neg hc2_pos hsin_neg
      linarith
    have hst := tri_area_eq_disk_edges hv hu hw hdet_vuw
    have hsum := hAngle_sum_lt_pi hv hu hw hdet_vuw
    have h1 : diskEdgeArea (toDisk u hu) (toDisk v hv) + diskEdgeArea (toDisk v hv) (toDisk w hw) <
        diskEdgeArea (toDisk u hu) (toDisk w hw) := by
      have hvu_a := diskEdgeArea_antisymm (toDisk u hu) (toDisk v hv)
      have hwv_a := diskEdgeArea_antisymm (toDisk v hv) (toDisk w hw)
      linarith
    have h2 := diskEdgeArea_le_mink hu hw
    have h3 : sqrt ((mink u w - 1) / 2) ≤ y := sqrt_le_iff.mpr ⟨hy0, hy_sq⟩
    have h4 : arctan (sqrt ((mink u w - 1) / 2)) ≤ a := (arctan_strictMono.monotone h3).trans hy_at
    linarith
  -- Helper for convex cases (k = 1, 2, 3): 0 < θ < π
  have hpos_setup : 0 < θ → θ < π →
      diskEdgeArea (toDisk u hu) (toDisk v hv) + diskEdgeArea (toDisk v hv) (toDisk w hw) =
        diskEdgeArea (toDisk u hu) (toDisk w hw) + (π - θ - 2 * hAngle u v w) ∧
      cos (hAngle u v w) = (c * mink u w - c) / (sqrt (c ^ 2 - 1) * sqrt (mink u w ^ 2 - 1)) ∧
      1 < mink u w := by
    intro hθ0 hθπ
    have hsin_pos : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 hθπ
    have hdet_pos : 0 < det3 v w u := by rw [hdet_vwu]; exact mul_pos hc2_pos hsin_pos
    have huw_ne : u ≠ w := fun h => by
      have : det3 v w u = 0 := by rw [h]; dsimp [det3]; ring
      linarith
    have hm1 : 1 < mink u w :=
      lt_of_le_of_ne (mink_ge_one hu hw) (fun h => huw_ne ((mink_eq_one_iff hu hw).mp h.symm))
    have hst := tri_area_eq_disk_edges hv hw hu hdet_pos
    have hwu_a := diskEdgeArea_antisymm (toDisk u hu) (toDisk w hw)
    have hang_v : hAngle v w u = θ := by
      apply injOn_cos ⟨hAngle_nonneg _ _ _, hAngle_le_pi _ _ _⟩ ⟨hθ0.le, hθπ.le⟩
      rw [cos_hAngle hv hw hu hvw_ne hvu, hvw, mink_comm v u, huv, mink_comm w u, hmink_uw]
      have hs : sqrt (c ^ 2 - 1) * sqrt (c ^ 2 - 1) = c ^ 2 - 1 := mul_self_sqrt (by nlinarith)
      rw [hs]
      have hc2 : c ^ 2 - 1 ≠ 0 := by nlinarith
      field_simp [hc2]; ring
    have hang_eq : hAngle w u v = hAngle u v w := by
      apply injOn_cos ⟨hAngle_nonneg _ _ _, hAngle_le_pi _ _ _⟩ ⟨hAngle_nonneg _ _ _, hAngle_le_pi _ _ _⟩
      rw [cos_hAngle hw hu hv huw_ne.symm hvw_ne.symm, cos_hAngle hu hv hw hvu.symm huw_ne]
      rw [mink_comm w u, mink_comm w v, hvw, huv]; ring
    have hcb : cos (hAngle u v w) = (c * mink u w - c) / (sqrt (c ^ 2 - 1) * sqrt (mink u w ^ 2 - 1)) := by
      rw [cos_hAngle hu hv hw hvu.symm huw_ne, huv, hvw]
    exact ⟨by linarith, hcb, hm1⟩
  have hca_c : cos (alpha d) = c / (1 + c) := hca_eq
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl
  · -- k = 1
    have hθ_eq : θ = alpha d := by dsimp [θ]; push_cast; ring
    obtain ⟨hpair, hcb, _⟩ := hpos_setup (by rw [hθ_eq]; exact alpha_pos d) (by rw [hθ_eq]; linarith)
    have hmw : mink u w = c := by
      rw [hmink_uw, hθ_eq, hca_c]
      have hden : 1 + c ≠ 0 := by linarith
      field_simp [hden]; ring
    have hbeta : hAngle u v w = alpha d := by
      apply injOn_cos ⟨hAngle_nonneg _ _ _, hAngle_le_pi _ _ _⟩ ⟨(alpha_pos d).le, arccos_le_pi _⟩
      rw [hcb, hmw, hca_c]
      have hs : sqrt (c ^ 2 - 1) * sqrt (c ^ 2 - 1) = c ^ 2 - 1 := mul_self_sqrt hc2_pos.le
      rw [hs]
      have hc2 : c ^ 2 - 1 ≠ 0 := hc2_pos.ne'
      have hden : 1 + c ≠ 0 := by linarith
      field_simp [hc2, hden]; ring
    have hde : diskEdgeArea (toDisk u hu) (toDisk w hw) ≤ 7445 / 10000 :=
      (diskEdgeArea_le_of_contact hu hw hd0 hmw).trans (two_uVal_band_le hd1 hd2)
    rw [hpair, hθ_eq, hbeta]; linarith
  · -- k = 2
    have hθ_eq : θ = 2 * alpha d := by dsimp [θ]
    obtain ⟨hpair, hcb, hm1⟩ := hpos_setup (by rw [hθ_eq]; linarith) (by rw [hθ_eq]; linarith)
    have hden : 1 + c ≠ 0 := by linarith
    have hc2_ne : c ^ 2 - 1 ≠ 0 := hc2_pos.ne'
    have hm_sub : mink u w - 1 = 2 * (c - 1) * (1 + 2 * c) / (1 + c) := by
      rw [hmink_uw, hθ_eq, cos_two_mul_eq, hca_c]
      field_simp [hden]; ring
    have hm_add : mink u w + 1 = 4 * c ^ 2 / (1 + c) := by
      have : mink u w + 1 = (mink u w - 1) + 2 := by ring
      rw [this, hm_sub]; field_simp [hden]; ring
    have hm2_nn : 0 ≤ mink u w ^ 2 - 1 := by nlinarith only [hm1]
    have hcb_sq : cos (hAngle u v w) ^ 2 = cos (alpha d / 2) ^ 2 := by
      rw [cos_half_sq, hca_c, hcb, div_pow, mul_pow,
        sq_sqrt hc2_pos.le, sq_sqrt hm2_nn]
      have hfac : mink u w ^ 2 - 1 = (mink u w - 1) * (mink u w + 1) := by ring
      have hnum : (c * mink u w - c) ^ 2 = c ^ 2 * (mink u w - 1) ^ 2 := by ring
      rw [hfac, hnum, hm_sub, hm_add]
      have hne1 : 2 * (c - 1) * (1 + 2 * c) ≠ 0 := by nlinarith only [hc1]
      have hne2 : c ≠ 0 := by linarith
      field_simp [hden, hc2_ne, hne1, hne2]; ring
    have hcb_nn : 0 ≤ cos (hAngle u v w) := by
      rw [hcb]
      exact div_nonneg (by nlinarith only [hc1, hm1]) (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
    have hca2_nn : 0 ≤ cos (alpha d / 2) :=
      cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have hbeta : hAngle u v w = alpha d / 2 := by
      apply injOn_cos ⟨hAngle_nonneg _ _ _, hAngle_le_pi _ _ _⟩ ⟨by linarith, by linarith⟩
      nlinarith only [hcb_sq, hcb_nn, hca2_nn]
    have hmsq : (mink u w - 1) / 2 ≤ (6915 / 10000 : ℝ) ^ 2 := by
      rw [hmink_uw, hθ_eq]
      have : (c ^ 2 - (c ^ 2 - 1) * cos (2 * alpha d) - 1) / 2 = (c ^ 2 - 1) * (1 - cos (2 * alpha d)) / 2 := by ring
      rw [this]; nlinarith only [hc2_pos, hc2_hi, hck2]
    have hde : diskEdgeArea (toDisk u hu) (toDisk w hw) ≤ 2 * (6060 / 10000) := by
      have h1 := diskEdgeArea_le_mink hu hw
      have h2 : sqrt ((mink u w - 1) / 2) ≤ 6915 / 10000 := sqrt_le_iff.mpr ⟨by norm_num, hmsq⟩
      have h3 := (arctan_strictMono.monotone h2).trans hat2
      linarith
    rw [hpair, hθ_eq, hbeta]; linarith
  · -- k = 3
    have hθ_eq : θ = 3 * alpha d := by dsimp [θ]
    obtain ⟨hpair, hcb, hm1⟩ := hpos_setup (by rw [hθ_eq]; linarith) (by rw [hθ_eq]; linarith)
    have hm_hi : mink u w ≤ 2386 / 1000 := by
      rw [hmink_uw, hθ_eq]
      have : c ^ 2 - (c ^ 2 - 1) * cos (3 * alpha d) = 1 + (c ^ 2 - 1) * (1 - cos (3 * alpha d)) := by ring
      rw [this]; nlinarith only [hc2_pos, hc2_hi, hck3]
    have hmsq : (mink u w - 1) / 2 ≤ (8330 / 10000 : ℝ) ^ 2 := by
      rw [hmink_uw, hθ_eq]
      have : (c ^ 2 - (c ^ 2 - 1) * cos (3 * alpha d) - 1) / 2 = (c ^ 2 - 1) * (1 - cos (3 * alpha d)) / 2 := by ring
      rw [this]; nlinarith only [hc2_pos, hc2_hi, hck3]
    have hde : diskEdgeArea (toDisk u hu) (toDisk w hw) ≤ 2 * (6950 / 10000) := by
      have h1 := diskEdgeArea_le_mink hu hw
      have h2 : sqrt ((mink u w - 1) / 2) ≤ 8330 / 10000 := sqrt_le_iff.mpr ⟨by norm_num, hmsq⟩
      have h3 := (arctan_strictMono.monotone h2).trans hat3
      linarith
    have hcb_nn : 0 ≤ cos (hAngle u v w) := by
      rw [hcb]
      exact div_nonneg (by nlinarith only [hc1, hm1]) (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
    have hm2_nn : 0 ≤ mink u w ^ 2 - 1 := by nlinarith only [hm1]
    have hcb_sq_eq : cos (hAngle u v w) ^ 2 = (c ^ 2 / (c ^ 2 - 1)) * ((mink u w - 1) / (mink u w + 1)) := by
      rw [hcb, div_pow, mul_pow, sq_sqrt hc2_pos.le, sq_sqrt hm2_nn]
      have hm_ne : mink u w - 1 ≠ 0 := by linarith
      have hm_ne2 : mink u w + 1 ≠ 0 := by linarith
      have hc2_ne : c ^ 2 - 1 ≠ 0 := hc2_pos.ne'
      have hfac : mink u w ^ 2 - 1 = (mink u w - 1) * (mink u w + 1) := by ring
      rw [hfac]; field_simp [hm_ne, hm_ne2, hc2_ne]
    have hf1 : c ^ 2 / (c ^ 2 - 1) ≤ (1304786 / 1000000 : ℝ) ^ 2 / ((1304786 / 1000000 : ℝ) ^ 2 - 1) := by
      rw [div_le_div_iff₀ hc2_pos (by norm_num)]
      have hc_lo' : (1304786 / 1000000 : ℝ) < c := hc_lo
      nlinarith only [hc_lo']
    have hf2 : (mink u w - 1) / (mink u w + 1) ≤ (2386 / 1000 - 1 : ℝ) / (2386 / 1000 + 1) := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hcb_sq_le : cos (hAngle u v w) ^ 2 ≤ (1 - (88 / 1000 : ℝ) ^ 2 / 2) ^ 2 := by
      rw [hcb_sq_eq]
      have hmul := mul_le_mul hf1 hf2 (div_nonneg (by linarith) (by linarith)) (by norm_num)
      norm_num at hmul ⊢
      linarith
    have hcb_le_cos : cos (hAngle u v w) ≤ cos (88 / 1000 : ℝ) := by
      have h1 : cos (hAngle u v w) ≤ 1 - (88 / 1000 : ℝ) ^ 2 / 2 := by nlinarith only [hcb_sq_le, hcb_nn]
      exact h1.trans (cos_ge_taylor2 (by norm_num))
    have hbeta_ge : (88 / 1000 : ℝ) ≤ hAngle u v w := by
      by_contra hlt; push Not at hlt
      have := strictAntiOn_cos ⟨hAngle_nonneg _ _ _, hAngle_le_pi _ _ _⟩ ⟨by norm_num, by linarith⟩ hlt
      linarith
    rw [hpair, hθ_eq]; linarith
  · -- k = 4
    have hθ_eq : θ = 4 * alpha d := by dsimp [θ]
    have hsin_neg : sin θ < 0 := by
      rw [← sin_sub_two_pi]
      exact sin_neg_of_neg_of_neg_pi_lt (by rw [hθ_eq]; linarith) (by rw [hθ_eq]; linarith)
    refine hneg_case hsin_neg (by norm_num) ?_ hat4 (by norm_num)
    rw [hmink_uw, hθ_eq]
    have : (c ^ 2 - (c ^ 2 - 1) * cos (4 * alpha d) - 1) / 2 = (c ^ 2 - 1) * (1 - cos (4 * alpha d)) / 2 := by ring
    rw [this]; nlinarith only [hc2_pos, hc2_hi, hck4]
  · -- k = 5
    have hθ_eq : θ = 5 * alpha d := by dsimp [θ]
    have hsin_neg : sin θ < 0 := by
      rw [← sin_sub_two_pi]
      exact sin_neg_of_neg_of_neg_pi_lt (by rw [hθ_eq]; linarith) (by rw [hθ_eq]; linarith)
    refine hneg_case hsin_neg (by norm_num) ?_ hat5 (by norm_num)
    rw [hmink_uw, hθ_eq]
    have : (c ^ 2 - (c ^ 2 - 1) * cos (5 * alpha d) - 1) / 2 = (c ^ 2 - 1) * (1 - cos (5 * alpha d)) / 2 := by ring
    rw [this]; nlinarith only [hc2_pos, hc2_hi, hck5]
  · -- k = 6
    have hθ_eq : θ = 6 * alpha d := by dsimp [θ]
    have hsin_neg : sin θ < 0 := by
      rw [← sin_sub_two_pi]
      exact sin_neg_of_neg_of_neg_pi_lt (by rw [hθ_eq]; linarith) (by rw [hθ_eq]; linarith)
    refine hneg_case hsin_neg (by norm_num) ?_ hat6 (by norm_num)
    rw [hmink_uw, hθ_eq]
    have : (c ^ 2 - (c ^ 2 - 1) * cos (6 * alpha d) - 1) / 2 = (c ^ 2 - 1) * (1 - cos (6 * alpha d)) / 2 := by ring
    rw [this]; nlinarith only [hc2_pos, hc2_hi, hck6]

set_option maxHeartbeats 1200000 in
/-- Dual-component face decomposition for the triangle-square band:
produces non-triangular boundary vertices Vbd_nonTri and heavy square faces Q_set
satisfying the two charging bounds, exact square areas, and contact-edge boundary property. -/
lemma face_decomp_H2 {n : ℕ} {d : ℝ} (hd1 : 76217 / 100000 ≤ d) (hd2 : d ≤ 76218 / 100000)
    {p : Fin n → Vec3} (hp : ∀ i, isHPoint (p i))
    (hsep : ∀ i j : Fin n, i ≠ j → cosh d ≤ mink (p i) (p j))
    (D : ValidTri (fun i => klein (p i)))
    (hG_sub : edgesG p d ⊆ edgesOf D.tris)
    (Tin : Finset (Fin n × Fin n × Fin n))
    (hTin_sub : Tin ⊆ D.tris)
    (hbd_in_G : ∀ e ∈ hullDirEdges Tin, mkEdge e.1 e.2 ∈ edgesG p d)
    (hv_int : ∀ v : Fin n, v ∉ (hullDirEdges Tin).image Prod.fst → ∑ t ∈ Tin, triAngleAt p t v = 2 * π) :
    ∃ (Vbd_nonTri : Finset (Fin n)) (Q_set : Finset (Finset (Fin n × Fin n × Fin n))),
      Vbd_nonTri ⊆ (hullDirEdges Tin).image Prod.fst ∧
      (n : ℝ) - (((hullDirEdges Tin).image Prod.fst).card : ℝ) + (Vbd_nonTri.card : ℝ) ≤
        4 * (((edgesOf Tin) \ edgesG p d).card : ℝ) ∧
      (n : ℝ) - (((hullDirEdges Tin).image Prod.fst).card : ℝ) ≤
        3 * (((edgesOf Tin) \ edgesG p d).card : ℝ) + (Q_set.card : ℝ) ∧
      (∀ C ∈ Q_set, C ⊆ Tin ∧ C.card = 2 ∧
        ∑ t ∈ C, (π - (hAngle (p t.1) (p t.2.1) (p t.2.2) +
          hAngle (p t.2.1) (p t.2.2) (p t.1) + hAngle (p t.2.2) (p t.1) (p t.2.1))) =
          2 * π - 4 * alpha4 d) ∧
      Set.PairwiseDisjoint (Q_set : Set (Finset (Fin n × Fin n × Fin n))) id ∧
      (∀ t1 ∈ Tin \ Q_set.biUnion id, ∀ t2 ∈ Q_set.biUnion id,
        ∀ e ∈ triDirEdges t1, (e.2, e.1) ∈ triDirEdges t2 → mkEdge e.1 e.2 ∈ edgesG p d) ∧
      (∀ v ∈ ((hullDirEdges Tin).image Prod.fst) \ Vbd_nonTri,
        ∃ k : ℕ, ∑ t ∈ Tin, triAngleAt p t v = (k : ℝ) * alpha d) := by
  classical
  have hd0 : 0 < d := by linarith
  let Q : Fin n → ℝ × ℝ := fun i => klein (p i)
  let EG := edgesG p d
  let Ein := edgesOf Tin
  let Bdir := hullDirEdges Tin
  let Vbd := Bdir.image Prod.fst
  let comp : Fin n × Fin n × Fin n → Finset (Fin n × Fin n × Fin n) :=
    fun t => Tin.filter (fun s => Relation.ReflTransGen (diagAdj Tin EG) t s)
  let Faces : Finset (Finset (Fin n × Fin n × Fin n)) := Tin.image comp
  have hcomp_self : ∀ t ∈ Tin, t ∈ comp t := fun t ht =>
    Finset.mem_filter.mpr ⟨ht, Relation.ReflTransGen.refl⟩
  have hcomp_eq_of_mem : ∀ {t1 t2 : Fin n × Fin n × Fin n}, t1 ∈ Tin → t2 ∈ comp t1 → comp t2 = comp t1 := by
    intro t1 t2 ht1 ht2
    have h12 := (Finset.mem_filter.mp ht2).2
    ext s; simp only [comp, Finset.mem_filter]
    exact ⟨fun ⟨hs, h2s⟩ => ⟨hs, h12.trans h2s⟩, fun ⟨hs, h1s⟩ => ⟨hs, (diagReach_symm h12).trans h1s⟩⟩
  have hFaces_sub : ∀ C ∈ Faces, C ⊆ Tin := fun C hC => by
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hC; exact Finset.filter_subset _ _
  have hFaces_ne : ∀ C ∈ Faces, C.Nonempty := fun C hC => by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hC; exact ⟨t, hcomp_self t ht⟩
  have hFaces_eq_of_mem : ∀ {C1 C2 : Finset (Fin n × Fin n × Fin n)}, C1 ∈ Faces → C2 ∈ Faces →
      ∀ t, t ∈ C1 → t ∈ C2 → C1 = C2 := by
    intro C1 C2 hC1 hC2 t ht1 ht2
    obtain ⟨a1, ha1, rfl⟩ := Finset.mem_image.mp hC1
    obtain ⟨a2, ha2, rfl⟩ := Finset.mem_image.mp hC2
    rw [← hcomp_eq_of_mem ha1 ht1, ← hcomp_eq_of_mem ha2 ht2]
  have hFaces_disj : Set.PairwiseDisjoint (Faces : Set (Finset (Fin n × Fin n × Fin n))) id := by
    intro C1 hC1 C2 hC2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro t ht1 ht2
    exact hne (hFaces_eq_of_mem hC1 hC2 t ht1 ht2)
  let diagOf : Finset (Fin n × Fin n × Fin n) → Finset (Fin n × Fin n) := fun C => (edgesOf C) \ EG
  have hdiag_disj : Set.PairwiseDisjoint (Faces : Set (Finset (Fin n × Fin n × Fin n))) diagOf := by
    intro C1 hC1 C2 hC2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨he1_in, he_nG⟩ := Finset.mem_sdiff.mp he1
    obtain ⟨he2_in, _⟩ := Finset.mem_sdiff.mp he2
    obtain ⟨t1, ht1, het1⟩ := Finset.mem_biUnion.mp he1_in
    obtain ⟨t2, ht2, het2⟩ := Finset.mem_biUnion.mp he2_in
    have hedge_dir : ∀ (t : Fin n × Fin n × Fin n) (x : Fin n × Fin n), x ∈ triEdges t →
        ∃ u v : Fin n, mkEdge u v = x ∧ (u, v) ∈ triDirEdges t := fun t x hx => by
      dsimp [triEdges] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      dsimp [triDirEdges]
      rcases hx with rfl | rfl | rfl
      · exact ⟨t.1, t.2.1, rfl, by simp⟩
      · exact ⟨t.2.1, t.2.2, rfl, by simp⟩
      · exact ⟨t.2.2, t.1, rfl, by simp⟩
    obtain ⟨u1, v1, hmk1, hd1'⟩ := hedge_dir t1 e het1
    obtain ⟨u2, v2, hmk2, hd2'⟩ := hedge_dir t2 e het2
    have hmeq : mkEdge u1 v1 = mkEdge u2 v2 := hmk1.trans hmk2.symm
    rw [mkEdge_eq_iff] at hmeq
    rcases hmeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have ht12 : t1 = t2 := D.edge_unique (u1, v1) t1 (hTin_sub (hFaces_sub C1 hC1 ht1))
        t2 (hTin_sub (hFaces_sub C2 hC2 ht2)) hd1' hd2'
      exact hne (hFaces_eq_of_mem hC1 hC2 t1 ht1 (ht12 ▸ ht2))
    · have hadj : diagAdj Tin EG t1 t2 :=
        ⟨hFaces_sub C1 hC1 ht1, hFaces_sub C2 hC2 ht2, (u1, v1), hd1', hd2', hmk1.symm ▸ he_nG⟩
      obtain ⟨a1, ha1, hC1eq⟩ := Finset.mem_image.mp hC1
      have ht2_in_C1 : t2 ∈ C1 := by
        rw [← hC1eq] at ht1 ⊢
        exact Finset.mem_filter.mpr ⟨hFaces_sub C2 hC2 ht2, (Finset.mem_filter.mp ht1).2.tail hadj⟩
      exact hne (hFaces_eq_of_mem hC1 hC2 t2 ht2_in_C1 ht2)
  have hdiag_union : Faces.biUnion diagOf = Ein \ EG := by
    ext e; simp only [Finset.mem_biUnion, Finset.mem_sdiff, diagOf, Ein, edgesOf]
    constructor
    · rintro ⟨C, hC, ⟨t, ht, het⟩, hnG⟩
      exact ⟨⟨t, hFaces_sub C hC ht, het⟩, hnG⟩
    · rintro ⟨⟨t, ht, het⟩, hnG⟩
      exact ⟨comp t, Finset.mem_image.mpr ⟨t, ht, rfl⟩, ⟨t, hcomp_self t ht, het⟩, hnG⟩
  have hdiag_sum : (Ein \ EG).card = ∑ C ∈ Faces, (diagOf C).card := by
    rw [← hdiag_union, Finset.card_biUnion hdiag_disj]
  -- Growing-subset induction for EVERY C ∈ Faces: |vertsOf C| ≤ |C| + 2 and |C| ≤ |diagOf C| + 1
  have hC_grow : ∀ C ∈ Faces, (vertsOf C).card ≤ C.card + 2 ∧ C.card ≤ (diagOf C).card + 1 := by
    intro C hC
    obtain ⟨t0, ht0_in, hCeq⟩ := Finset.mem_image.mp hC
    let intDiags : Finset (Fin n × Fin n × Fin n) → Finset (Fin n × Fin n) := fun S =>
      (edgesOf S \ EG).filter (fun x => ∃ t1 ∈ S, ∃ t2 ∈ S, t1 ≠ t2 ∧ x ∈ triEdges t1 ∧ x ∈ triEdges t2)
    have hstep : ∀ k : ℕ, ∀ S : Finset (Fin n × Fin n × Fin n),
        S ⊆ C → S.Nonempty → (C \ S).card = k →
        (vertsOf S).card ≤ S.card + 2 → S.card ≤ (intDiags S).card + 1 →
        (vertsOf C).card ≤ C.card + 2 ∧ C.card ≤ (intDiags C).card + 1 := by
      intro k
      induction k with
      | zero =>
        intro S hSC _ hk0 hv hd'
        have hCS : C \ S = ∅ := Finset.card_eq_zero.mp hk0
        have heq : S = C := Finset.Subset.antisymm hSC (Finset.sdiff_eq_empty_iff_subset.mp hCS)
        rw [← heq]; exact ⟨hv, hd'⟩
      | succ k ih =>
        intro S hSC hSne hk hv hd'
        obtain ⟨a, haS⟩ := hSne
        have hCS_ne : (C \ S).Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨b, hbCS⟩ := hCS_ne
        have hbC : b ∈ C := (Finset.mem_sdiff.mp hbCS).1
        have hb_nS : b ∉ S := (Finset.mem_sdiff.mp hbCS).2
        have hab_reach : Relation.ReflTransGen (diagAdj Tin EG) a b := by
          have haC : a ∈ C := hSC haS
          rw [← hCeq] at haC hbC
          exact (diagReach_symm (Finset.mem_filter.mp haC).2).trans (Finset.mem_filter.mp hbC).2
        obtain ⟨x, hxS, y, hynS, hxy⟩ := refTrans_exit hab_reach haS hb_nS
        have hyC : y ∈ C := by
          have hxC : x ∈ C := hSC hxS
          rw [← hCeq] at hxC ⊢
          exact Finset.mem_filter.mpr ⟨hxy.2.1, (Finset.mem_filter.mp hxC).2.tail hxy⟩
        obtain ⟨_, _, e, hex, hey, henG⟩ := hxy
        let S' := insert y S
        have hS'_sub : S' ⊆ C := Finset.insert_subset_iff.mpr ⟨hyC, hSC⟩
        have hS'_card : S'.card = S.card + 1 := Finset.card_insert_of_notMem hynS
        have hCS'_card : (C \ S').card = k := by
          have h1 := Finset.card_sdiff_add_card_eq_card hSC
          have h2 := Finset.card_sdiff_add_card_eq_card hS'_sub
          omega
        have hv' : (vertsOf S').card ≤ S'.card + 2 := by
          set w := triOppVert y (e.2, e.1)
          have hspy := triOpen_of_dirEdge (Q := Q) hey (tri_verts_ne (hTin_sub (hFaces_sub C hC hyC)))
          have hspx := triOpen_of_dirEdge (Q := Q) hex (tri_verts_ne (hTin_sub (hFaces_sub C hC (hSC hxS))))
          have hsub_v : vertsOf S' ⊆ insert w (vertsOf S) := by
            intro v hv_in
            obtain ⟨t, ht, hvt⟩ := Finset.mem_biUnion.mp hv_in
            rcases Finset.mem_insert.mp ht with rfl | htS
            · rw [hspy.2.2.2.2.1] at hvt
              simp only [Finset.mem_insert, Finset.mem_singleton] at hvt
              rcases hvt with rfl | rfl | rfl
              · apply Finset.mem_insert_of_mem
                exact Finset.mem_biUnion.mpr ⟨x, hxS, by rw [hspx.2.2.2.2.1]; simp⟩
              · apply Finset.mem_insert_of_mem
                exact Finset.mem_biUnion.mpr ⟨x, hxS, by rw [hspx.2.2.2.2.1]; simp⟩
              · exact Finset.mem_insert_self w _
            · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨t, htS, hvt⟩)
          have hle := (Finset.card_le_card hsub_v).trans (Finset.card_insert_le _ _)
          omega
        have hd'' : S'.card ≤ (intDiags S').card + 1 := by
          have hsub_d : insert (mkEdge e.1 e.2) (intDiags S) ⊆ intDiags S' := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hzS
            · have hspx := triOpen_of_dirEdge (Q := Q) hex (tri_verts_ne (hTin_sub (hFaces_sub C hC (hSC hxS))))
              have hspy := triOpen_of_dirEdge (Q := Q) hey (tri_verts_ne (hTin_sub (hFaces_sub C hC hyC)))
              have hex_e : mkEdge e.1 e.2 ∈ triEdges x := by rw [hspx.2.2.1]; simp
              have hey_e : mkEdge e.1 e.2 ∈ triEdges y := by rw [hspy.2.2.1, mkEdge_symm e.2 e.1]; simp
              have hxy_ne : x ≠ y := fun h => hynS (h ▸ hxS)
              refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
                ⟨Finset.mem_biUnion.mpr ⟨x, Finset.mem_insert_of_mem hxS, hex_e⟩, henG⟩,
                x, Finset.mem_insert_of_mem hxS, y, Finset.mem_insert_self _ _, hxy_ne, hex_e, hey_e⟩
            · obtain ⟨hz1, t1, ht1, t2, ht2, hne, h1, h2⟩ := Finset.mem_filter.mp hzS
              obtain ⟨hz_in, hz_nG⟩ := Finset.mem_sdiff.mp hz1
              obtain ⟨t0', ht0', ht0'_e⟩ := Finset.mem_biUnion.mp hz_in
              exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
                ⟨Finset.mem_biUnion.mpr ⟨t0', Finset.mem_insert_of_mem ht0', ht0'_e⟩, hz_nG⟩,
                t1, Finset.mem_insert_of_mem ht1, t2, Finset.mem_insert_of_mem ht2, hne, h1, h2⟩
          have hnot : mkEdge e.1 e.2 ∉ intDiags S := by
            intro hmem
            obtain ⟨_, t1, ht1, t2, ht2, hne, h1, h2⟩ := Finset.mem_filter.mp hmem
            have hmem_dir : ∀ t ∈ S, mkEdge e.1 e.2 ∈ triEdges t → t = x := fun t ht het => by
              have hdir_or : (e.1, e.2) ∈ triDirEdges t ∨ (e.2, e.1) ∈ triDirEdges t := by
                dsimp [triEdges] at het; simp only [Finset.mem_insert, Finset.mem_singleton] at het
                dsimp [triDirEdges]; simp only [Finset.mem_insert, Finset.mem_singleton]
                rcases het with h | h | h <;> rw [mkEdge_eq_iff] at h <;> rcases h with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
                · left; left; exact Prod.ext h1' h2'
                · right; left; exact Prod.ext h2' h1'
                · left; right; left; exact Prod.ext h1' h2'
                · right; right; left; exact Prod.ext h2' h1'
                · left; right; right; exact Prod.ext h1' h2'
                · right; right; right; exact Prod.ext h2' h1'
              rcases hdir_or with hd1' | hd2'
              · exact D.edge_unique e t (hTin_sub (hFaces_sub C hC (hSC ht)))
                  x (hTin_sub (hFaces_sub C hC (hSC hxS))) hd1' hex
              · exfalso
                have hty : t = y := D.edge_unique (e.2, e.1) t (hTin_sub (hFaces_sub C hC (hSC ht)))
                  y (hTin_sub (hFaces_sub C hC hyC)) hd2' hey
                exact hynS (hty ▸ ht)
            exact hne ((hmem_dir t1 ht1 h1).trans (hmem_dir t2 ht2 h2).symm)
          have hcard := Finset.card_le_card hsub_d
          rw [Finset.card_insert_of_notMem hnot] at hcard
          omega
        exact ih S' hS'_sub (Finset.insert_nonempty _ _) hCS'_card hv' hd''
    have ht0C : t0 ∈ C := by rw [← hCeq]; exact hcomp_self t0 ht0_in
    have hbase_v : (vertsOf {t0}).card ≤ ({t0} : Finset _).card + 2 := by
      have : vertsOf {t0} = {t0.1, t0.2.1, t0.2.2} := by simp [vertsOf]
      rw [this, Finset.card_singleton]
      exact (Finset.card_insert_le _ _).trans (by
        have := Finset.card_insert_le t0.2.1 ({t0.2.2} : Finset (Fin n))
        simp at this; omega)
    have hres := hstep (C \ {t0}).card {t0} (Finset.singleton_subset_iff.mpr ht0C)
      (Finset.singleton_nonempty _) rfl hbase_v (by simp)
    have hsub_int : intDiags C ⊆ diagOf C := Finset.filter_subset _ _
    exact ⟨hres.1, hres.2.trans (Nat.add_le_add_right (Finset.card_le_card hsub_int) 1)⟩
  have hsingleton_angle : ∀ t ∈ Tin, (comp t).card = 1 →
      ∀ v : Fin n, (v = t.1 ∨ v = t.2.1 ∨ v = t.2.2) → triAngleAt p t v = alpha d := by
    intro t ht hcard1 v hv
    have hedge_in_G : ∀ e ∈ triDirEdges t, mkEdge e.1 e.2 ∈ EG := by
      rintro ⟨ea, eb⟩ he
      by_contra hnG
      by_cases hopp : (eb, ea) ∈ dirEdgesOf Tin
      · obtain ⟨t2, ht2, he2⟩ := Finset.mem_biUnion.mp hopp
        have ht2_ne : t2 ≠ t := by
          intro heq; subst heq
          have h1 := triOpen_of_dirEdge (Q := Q) he (tri_verts_ne (hTin_sub ht))
          rw [h1.2.2.2.1] at he2; simp only [Finset.mem_insert, Finset.mem_singleton] at he2
          rcases he2 with h' | h' | h'
          · exact h1.2.2.2.2.2.1 (Prod.mk.inj h').1.symm
          · exact h1.2.2.2.2.2.2.2 (Prod.mk.inj h').2.symm
          · exact h1.2.2.2.2.2.2.1 (Prod.mk.inj h').1
        have ht2_in : t2 ∈ comp t := Finset.mem_filter.mpr ⟨ht2, Relation.ReflTransGen.single ⟨ht, ht2, (ea, eb), he, he2, hnG⟩⟩
        have hpair : ({t, t2} : Finset _) ⊆ comp t := Finset.insert_subset_iff.mpr ⟨hcomp_self t ht, Finset.singleton_subset_iff.mpr ht2_in⟩
        have hle := Finset.card_le_card hpair
        rw [Finset.card_pair ht2_ne.symm] at hle; omega
      · exact hnG (hbd_in_G (ea, eb) (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨t, ht, he⟩, hopp⟩))
    have hm12 : mink (p t.1) (p t.2.1) = cosh d :=
      (mkEdge_mem_edgesG.mp (hedge_in_G (t.1, t.2.1) (by simp [triDirEdges]))).2
    have hm23 : mink (p t.2.1) (p t.2.2) = cosh d :=
      (mkEdge_mem_edgesG.mp (hedge_in_G (t.2.1, t.2.2) (by simp [triDirEdges]))).2
    have hm31 : mink (p t.2.2) (p t.1) = cosh d :=
      (mkEdge_mem_edgesG.mp (hedge_in_G (t.2.2, t.1) (by simp [triDirEdges]))).2
    obtain ⟨h12, h13, h23⟩ := tri_verts_ne (hTin_sub ht)
    rcases hv with rfl | rfl | rfl
    · simp only [triAngleAt, ↓reduceIte]
      exact equilateral_angle hd0 (hp _) (hp _) (hp _) hm12 (mink_comm _ _ ▸ hm31) hm23
    · simp only [triAngleAt, h12.symm, ↓reduceIte]
      exact equilateral_angle hd0 (hp _) (hp _) (hp _) hm23 (mink_comm _ _ ▸ hm12) hm31
    · simp only [triAngleAt, h13.symm, h23.symm, ↓reduceIte]
      exact equilateral_angle hd0 (hp _) (hp _) (hp _) hm31 (mink_comm _ _ ▸ hm23) hm12
  let F2 : Fin n → Finset (Finset (Fin n × Fin n × Fin n)) :=
    fun v => Faces.filter (fun C => C.card = 2 ∧ v ∈ vertsOf C)
  let F3 : Fin n → Finset (Finset (Fin n × Fin n × Fin n)) :=
    fun v => Faces.filter (fun C => 3 ≤ C.card ∧ v ∈ vertsOf C)
  have hF_nonempty : ∀ v : Fin n, v ∉ Vbd → (F3 v).Nonempty ∨ (F2 v).Nonempty := by
    intro v hv_nVbd
    by_contra hnone; push Not at hnone
    obtain ⟨h3e, h2e⟩ := hnone
    let Tv := Tin.filter (fun t => v = t.1 ∨ v = t.2.1 ∨ v = t.2.2)
    have hall1 : ∀ t ∈ Tv, (comp t).card = 1 := fun t ht => by
      obtain ⟨ht_in, hv_in⟩ := Finset.mem_filter.mp ht
      have hge1 : 1 ≤ (comp t).card := Finset.card_pos.mpr ⟨t, hcomp_self t ht_in⟩
      have hv_comp : v ∈ vertsOf (comp t) := Finset.mem_biUnion.mpr ⟨t, hcomp_self t ht_in, by
        simp only [Finset.mem_insert, Finset.mem_singleton]; exact hv_in⟩
      have hc_mem : comp t ∈ Faces := Finset.mem_image.mpr ⟨t, ht_in, rfl⟩
      have hne2 : (comp t).card ≠ 2 := fun h => by
        have : comp t ∈ F2 v := Finset.mem_filter.mpr ⟨hc_mem, h, hv_comp⟩
        rw [h2e] at this; exact Finset.notMem_empty _ this
      have hlt3 : ¬ (3 ≤ (comp t).card) := fun h => by
        have : comp t ∈ F3 v := Finset.mem_filter.mpr ⟨hc_mem, h, hv_comp⟩
        rw [h3e] at this; exact Finset.notMem_empty _ this
      omega
    have hsum_eq : ∑ t ∈ Tin, triAngleAt p t v = (Tv.card : ℝ) * alpha d := by
      have h1 : ∑ t ∈ Tin, triAngleAt p t v = ∑ t ∈ Tv, triAngleAt p t v := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun t ht hnt => ?_
        simp only [Tv, Finset.mem_filter, ht, true_and, not_or] at hnt
        simp [triAngleAt, hnt.1, hnt.2.1, hnt.2.2]
      rw [h1, Finset.sum_congr rfl fun t ht =>
        hsingleton_angle t (Finset.mem_filter.mp ht).1 (hall1 t ht) v (Finset.mem_filter.mp ht).2]
      rw [Finset.sum_const, nsmul_eq_mul]
    exact no_int_mul_alpha_eq_two_pi_band hd1 hd2 Tv.card (hsum_eq.symm.trans (hv_int v hv_nVbd))
  let charge : Fin n → Finset (Fin n × Fin n × Fin n) → ℝ := fun v C =>
    if (F3 v).Nonempty then
      if C ∈ F3 v then (1 : ℝ) / ((F3 v).card : ℝ) else 0
    else
      if C ∈ F2 v then (1 : ℝ) / ((F2 v).card : ℝ) else 0
  have hcharge_sum_v : ∀ v ∈ Finset.univ \ Vbd, ∑ C ∈ Faces, charge v C = 1 := by
    intro v hv
    have hv_nVbd : v ∉ Vbd := (Finset.mem_sdiff.mp hv).2
    dsimp only [charge]
    split_ifs with h3
    · rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
        Finset.sum_const, nsmul_eq_mul]
      have hpos : ((F3 v).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr h3).ne'
      field_simp [hpos]; rfl
    · have h2 : (F2 v).Nonempty := (hF_nonempty v hv_nVbd).resolve_left h3
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
        Finset.sum_const, nsmul_eq_mul]
      have hpos : ((F2 v).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr h2).ne'
      field_simp [hpos]; rfl
  have hcharge_le_one : ∀ v C, charge v C ≤ 1 := fun v C => by
    dsimp only [charge]; split_ifs with h3 hC3 hC2
    · exact div_le_one_of_le₀ (by exact_mod_cast Finset.card_pos.mpr h3) (Nat.cast_nonneg _)
    · norm_num
    · have h2 : 0 < (F2 v).card := Finset.card_pos.mpr ⟨C, hC2⟩
      exact div_le_one_of_le₀ (by exact_mod_cast h2) (Nat.cast_nonneg _)
    · norm_num
  have hcharge_zero_of_not_vert : ∀ v C, v ∉ vertsOf C → charge v C = 0 := fun v C hv => by
    dsimp only [charge]; split_ifs with h3 hC3 hC2
    · exact absurd (Finset.mem_filter.mp hC3).2.2 hv
    · rfl
    · exact absurd (Finset.mem_filter.mp hC2).2.2 hv
    · rfl
  -- Define Vbd_nonTri and Q_set
  let Vbd_nonTri : Finset (Fin n) := Vbd.filter (fun v => ∃ C ∈ Faces, 2 ≤ C.card ∧ v ∈ vertsOf C)
  let Q_set : Finset (Finset (Fin n × Fin n × Fin n)) :=
    Faces.filter (fun C => C.card = 2 ∧ 3 < ∑ v ∈ Finset.univ \ Vbd, charge v C)
  -- (1) Vbd_nonTri ⊆ Vbd
  have hVbd_sub : Vbd_nonTri ⊆ Vbd := Finset.filter_subset _ _
  -- (2) n - b + B ≤ 4 * F
  have hbound_4F : (n : ℝ) - (Vbd.card : ℝ) + (Vbd_nonTri.card : ℝ) ≤ 4 * ((Ein \ EG).card : ℝ) := by
    let BigFaces := Faces.filter (fun C => 2 ≤ C.card)
    have hdisj_u : Disjoint (Finset.univ \ Vbd) Vbd_nonTri := by
      rw [Finset.disjoint_left]; intro v h1 h2
      exact (Finset.mem_sdiff.mp h1).2 (hVbd_sub h2)
    have hcover : (Finset.univ \ Vbd) ∪ Vbd_nonTri ⊆ BigFaces.biUnion vertsOf := by
      intro v hv
      rcases Finset.mem_union.mp hv with hv_int' | hv_bd
      · have hv_nVbd := (Finset.mem_sdiff.mp hv_int').2
        rcases hF_nonempty v hv_nVbd with ⟨C, hC⟩ | ⟨C, hC⟩
        · obtain ⟨hCF, hC3, hvC⟩ := Finset.mem_filter.mp hC
          exact Finset.mem_biUnion.mpr ⟨C, Finset.mem_filter.mpr ⟨hCF, by omega⟩, hvC⟩
        · obtain ⟨hCF, hC2, hvC⟩ := Finset.mem_filter.mp hC
          exact Finset.mem_biUnion.mpr ⟨C, Finset.mem_filter.mpr ⟨hCF, by omega⟩, hvC⟩
      · obtain ⟨_, C, hCF, hC2, hvC⟩ := Finset.mem_filter.mp hv_bd
        exact Finset.mem_biUnion.mpr ⟨C, Finset.mem_filter.mpr ⟨hCF, hC2⟩, hvC⟩
    have hcard_nat : (Finset.univ \ Vbd).card + Vbd_nonTri.card ≤ 4 * (Ein \ EG).card := by
      calc (Finset.univ \ Vbd).card + Vbd_nonTri.card
          = ((Finset.univ \ Vbd) ∪ Vbd_nonTri).card := (Finset.card_union_of_disjoint hdisj_u).symm
        _ ≤ (BigFaces.biUnion vertsOf).card := Finset.card_le_card hcover
        _ ≤ ∑ C ∈ BigFaces, (vertsOf C).card := Finset.card_biUnion_le
        _ ≤ ∑ C ∈ BigFaces, 4 * (diagOf C).card := Finset.sum_le_sum fun C hC => by
            obtain ⟨hCF, hC2⟩ := Finset.mem_filter.mp hC
            obtain ⟨hv_le, hd_ge⟩ := hC_grow C hCF
            omega
        _ = 4 * ∑ C ∈ BigFaces, (diagOf C).card := (Finset.mul_sum _ _ _).symm
        _ ≤ 4 * ∑ C ∈ Faces, (diagOf C).card :=
            Nat.mul_le_mul_left 4 (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
        _ = 4 * (Ein \ EG).card := by rw [hdiag_sum]
    have hVbd_sdiff : (Finset.univ \ Vbd).card + Vbd.card = n := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Vbd)
      simpa using this
    have h1 : ((Finset.univ \ Vbd).card : ℝ) + (Vbd.card : ℝ) = (n : ℝ) := by exact_mod_cast hVbd_sdiff
    have h2 : ((Finset.univ \ Vbd).card : ℝ) + (Vbd_nonTri.card : ℝ) ≤ 4 * ((Ein \ EG).card : ℝ) := by
      exact_mod_cast hcard_nat
    linarith
  -- (3) n - b ≤ 3 * F + Q
  have hcharge_bound_Q : ∀ C ∈ Faces,
      ∑ v ∈ Finset.univ \ Vbd, charge v C ≤
        3 * ((diagOf C).card : ℝ) + (if C ∈ Q_set then (1 : ℝ) else 0) := by
    intro C hC
    have hC_ge1 : 1 ≤ C.card := Finset.card_pos.mpr (hFaces_ne C hC)
    by_cases hC1 : C.card = 1
    · have h0 : ∀ v ∈ Finset.univ \ Vbd, charge v C = 0 := fun v _ => by
        dsimp only [charge]; split_ifs with h3 hC3 hC2
        · have := (Finset.mem_filter.mp hC3).2.1; omega
        · rfl
        · have := (Finset.mem_filter.mp hC2).2.1; omega
        · rfl
      rw [Finset.sum_eq_zero h0]; split_ifs <;> positivity
    · by_cases hC2 : C.card = 2
      · have hdiag_ge1 : (1 : ℝ) ≤ ((diagOf C).card : ℝ) := by
          have := (hC_grow C hC).2; exact_mod_cast (show 1 ≤ (diagOf C).card by omega)
        by_cases hQ : C ∈ Q_set
        · rw [if_pos hQ]
          have hsum_le_verts : ∑ v ∈ Finset.univ \ Vbd, charge v C ≤ ((vertsOf C).card : ℝ) := by
            have h1 : ∑ v ∈ Finset.univ \ Vbd, charge v C =
                ∑ v ∈ (Finset.univ \ Vbd).filter (fun v => v ∈ vertsOf C), charge v C := by
              symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun v hv hnv => ?_
              simp only [Finset.mem_filter, hv, true_and] at hnv
              exact hcharge_zero_of_not_vert v C hnv
            rw [h1]
            calc ∑ v ∈ (Finset.univ \ Vbd).filter (fun v => v ∈ vertsOf C), charge v C
                ≤ ∑ _v ∈ (Finset.univ \ Vbd).filter (fun v => v ∈ vertsOf C), (1 : ℝ) :=
                  Finset.sum_le_sum fun v _ => hcharge_le_one v C
              _ = (((Finset.univ \ Vbd).filter (fun v => v ∈ vertsOf C)).card : ℝ) := by simp
              _ ≤ ((vertsOf C).card : ℝ) := by
                  exact_mod_cast Finset.card_le_card (fun v hv => (Finset.mem_filter.mp hv).2)
          have hv4 : ((vertsOf C).card : ℝ) ≤ 4 := by
            have := (hC_grow C hC).1; exact_mod_cast (show (vertsOf C).card ≤ 4 by omega)
          linarith
        · rw [if_neg hQ, add_zero]
          have hle3 : ∑ v ∈ Finset.univ \ Vbd, charge v C ≤ 3 := by
            by_contra hgt3; push Not at hgt3
            exact hQ (Finset.mem_filter.mpr ⟨hC, hC2, hgt3⟩)
          linarith
      · have hC_ge3 : 3 ≤ C.card := by omega
        obtain ⟨hv_le, hd_ge⟩ := hC_grow C hC
        have hsum_le_verts : ∑ v ∈ Finset.univ \ Vbd, charge v C ≤ ((vertsOf C).card : ℝ) := by
          have h1 : ∑ v ∈ Finset.univ \ Vbd, charge v C =
              ∑ v ∈ (Finset.univ \ Vbd).filter (fun v => v ∈ vertsOf C), charge v C := by
            symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun v hv hnv => ?_
            simp only [Finset.mem_filter, hv, true_and] at hnv
            exact hcharge_zero_of_not_vert v C hnv
          rw [h1]
          calc ∑ v ∈ (Finset.univ \ Vbd).filter (fun v => v ∈ vertsOf C), charge v C
              ≤ ∑ _v ∈ (Finset.univ \ Vbd).filter (fun v => v ∈ vertsOf C), (1 : ℝ) :=
                Finset.sum_le_sum fun v _ => hcharge_le_one v C
            _ = (((Finset.univ \ Vbd).filter (fun v => v ∈ vertsOf C)).card : ℝ) := by simp
            _ ≤ ((vertsOf C).card : ℝ) := by
                exact_mod_cast Finset.card_le_card (fun v hv => (Finset.mem_filter.mp hv).2)
        have hnat : (vertsOf C).card ≤ 3 * (diagOf C).card := by omega
        have hreal : ((vertsOf C).card : ℝ) ≤ 3 * ((diagOf C).card : ℝ) := by exact_mod_cast hnat
        have hnn : (0 : ℝ) ≤ if C ∈ Q_set then 1 else 0 := by split_ifs <;> norm_num
        linarith
  have hbound_3FQ : (n : ℝ) - (Vbd.card : ℝ) ≤ 3 * ((Ein \ EG).card : ℝ) + (Q_set.card : ℝ) := by
    have htotal : ((Finset.univ \ Vbd).card : ℝ) ≤ 3 * ((Ein \ EG).card : ℝ) + (Q_set.card : ℝ) := by
      calc ((Finset.univ \ Vbd).card : ℝ)
          = ∑ _v ∈ Finset.univ \ Vbd, (1 : ℝ) := by simp
        _ = ∑ v ∈ Finset.univ \ Vbd, ∑ C ∈ Faces, charge v C := (Finset.sum_congr rfl hcharge_sum_v).symm
        _ = ∑ C ∈ Faces, ∑ v ∈ Finset.univ \ Vbd, charge v C := Finset.sum_comm
        _ ≤ ∑ C ∈ Faces, (3 * ((diagOf C).card : ℝ) + (if C ∈ Q_set then (1 : ℝ) else 0)) :=
            Finset.sum_le_sum hcharge_bound_Q
        _ = 3 * (∑ C ∈ Faces, ((diagOf C).card : ℝ)) + ∑ C ∈ Faces, (if C ∈ Q_set then (1 : ℝ) else 0) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = 3 * ((Ein \ EG).card : ℝ) + (Q_set.card : ℝ) := by
            rw [← Nat.cast_sum, ← hdiag_sum, Finset.sum_ite_mem,
              Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const, nsmul_eq_mul, mul_one]
    have hVbd_sdiff : (Finset.univ \ Vbd).card + Vbd.card = n := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Vbd)
      simpa using this
    have h1 : ((Finset.univ \ Vbd).card : ℝ) + (Vbd.card : ℝ) = (n : ℝ) := by exact_mod_cast hVbd_sdiff
    linarith
  -- (4) Every C ∈ Q_set is an exact hyperbolic square of area 2*pi - 4*alpha4 d
  have hQ_area : ∀ C ∈ Q_set, C ⊆ Tin ∧ C.card = 2 ∧
      ∑ t ∈ C, (π - (hAngle (p t.1) (p t.2.1) (p t.2.2) +
        hAngle (p t.2.1) (p t.2.2) (p t.1) + hAngle (p t.2.2) (p t.1) (p t.2.1))) =
        2 * π - 4 * alpha4 d := by
    intro C hCQ
    obtain ⟨hC, hC2, hgt3⟩ := Finset.mem_filter.mp hCQ
    refine ⟨hFaces_sub C hC, hC2, ?_⟩
    obtain ⟨t1, ht1C⟩ := hFaces_ne C hC
    have hne_sdiff : (C.erase t1).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ht1C]; omega)
    obtain ⟨t2, ht2_er⟩ := hne_sdiff
    have ht2C : t2 ∈ C := Finset.mem_of_mem_erase ht2_er
    have ht12 : t1 ≠ t2 := (Finset.ne_of_mem_erase ht2_er).symm
    have hC_pair : C = {t1, t2} := by
      have hsub : ({t1, t2} : Finset _) ⊆ C :=
        Finset.insert_subset_iff.mpr ⟨ht1C, Finset.singleton_subset_iff.mpr ht2C⟩
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair ht12, hC2])).symm
    have hreach12 : Relation.ReflTransGen (diagAdj Tin EG) t1 t2 := by
      obtain ⟨a0, ha0, hCeq⟩ := Finset.mem_image.mp hC
      have h1 := ht1C; have h2 := ht2C; rw [← hCeq] at h1 h2
      exact (diagReach_symm (Finset.mem_filter.mp h1).2).trans (Finset.mem_filter.mp h2).2
    have hadj12 : diagAdj Tin EG t1 t2 := by
      obtain ⟨x, hxS, y, hynS, hxy⟩ := refTrans_exit (S := {t1}) hreach12 (Finset.mem_singleton_self t1)
        (by simp [ht12.symm])
      have hx1 : x = t1 := Finset.mem_singleton.mp hxS
      subst hx1
      have hyC : y ∈ C := by
        obtain ⟨a0, ha0, hCeq⟩ := Finset.mem_image.mp hC
        have h1 := ht1C; rw [← hCeq] at h1 ⊢
        exact Finset.mem_filter.mpr ⟨hxy.2.1, (Finset.mem_filter.mp h1).2.tail hxy⟩
      rw [hC_pair] at hyC; simp only [Finset.mem_insert, Finset.mem_singleton] at hyC
      have hy2 : y = t2 := hyC.resolve_left (by simpa using hynS)
      rwa [← hy2]
    obtain ⟨ht1_in, ht2_in, ⟨a, b⟩, he1, he2, hab_nG⟩ := hadj12
    set c := triOppVert t1 (a, b)
    set d' := triOppVert t2 (b, a)
    have hsp1 := triOpen_of_dirEdge (Q := Q) he1 (tri_verts_ne (hTin_sub ht1_in))
    have hsp2 := triOpen_of_dirEdge (Q := Q) he2 (tri_verts_ne (hTin_sub ht2_in))
    have hdet1 : 0 < det3 (p a) (p b) (p c) := by
      have hor : 0 < orient (Q a) (Q b) (Q c) := by rw [hsp1.2.1]; exact (D.canon t1 (hTin_sub ht1_in)).2.2
      rw [orient_klein (hp a) (hp b) (hp c)] at hor
      exact (div_pos_iff_of_pos_right (mul_pos (mul_pos (hp a).1 (hp b).1) (hp c).1)).mp hor
    have hdet2 : 0 < det3 (p b) (p a) (p d') := by
      have hor : 0 < orient (Q b) (Q a) (Q d') := by rw [hsp2.2.1]; exact (D.canon t2 (hTin_sub ht2_in)).2.2
      rw [orient_klein (hp b) (hp a) (hp d')] at hor
      exact (div_pos_iff_of_pos_right (mul_pos (mul_pos (hp b).1 (hp a).1) (hp d').1)).mp hor
    have hab_ne : a ≠ b := hsp1.2.2.2.2.2.1
    have hbc_ne : b ≠ c := hsp1.2.2.2.2.2.2.1
    have hca_ne : c ≠ a := hsp1.2.2.2.2.2.2.2
    have had'_ne : a ≠ d' := hsp2.2.2.2.2.2.2.1
    have hbd'_ne : b ≠ d' := hsp2.2.2.2.2.2.2.2.symm
    have hcd'_ne : c ≠ d' := fun h => by
      rw [← h] at hdet2
      have : det3 (p b) (p a) (p c) = -det3 (p a) (p b) (p c) := by dsimp [det3]; ring
      linarith
    have hverts_eq : vertsOf C = {a, b, c, d'} := by
      rw [hC_pair]; dsimp [vertsOf]
      rw [Finset.biUnion_insert, Finset.singleton_biUnion, hsp1.2.2.2.2.1, hsp2.2.2.2.2.1]
      ext v; simp; tauto
    have hbd_edge_G : ∀ (t : Fin n × Fin n × Fin n), t ∈ C → ∀ e ∈ triDirEdges t,
        mkEdge e.1 e.2 ≠ mkEdge a b → mkEdge e.1 e.2 ∈ EG := by
      intro t ht e he hne_ab
      by_contra hnG
      by_cases hopp : (e.2, e.1) ∈ dirEdgesOf Tin
      · obtain ⟨t3, ht3_in, he3⟩ := Finset.mem_biUnion.mp hopp
        have ht3_C : t3 ∈ C := by
          obtain ⟨a0, ha0, hCeq⟩ := Finset.mem_image.mp hC
          have ht' := ht; rw [← hCeq] at ht' ⊢
          exact Finset.mem_filter.mpr ⟨ht3_in, (Finset.mem_filter.mp ht').2.tail
            ⟨hFaces_sub C hC ht, ht3_in, e, he, he3, hnG⟩⟩
        have ht3_ne_t : t3 ≠ t := by
          intro h; subst h
          have hne_v := tri_verts_ne (hTin_sub (hFaces_sub C hC ht))
          have h1 := triOpen_of_dirEdge (Q := Q) he hne_v
          rw [h1.2.2.2.1] at he3; simp only [Finset.mem_insert, Finset.mem_singleton] at he3
          rcases he3 with h' | h' | h'
          · exact h1.2.2.2.2.2.1 (Prod.mk.inj h').1.symm
          · exact h1.2.2.2.2.2.2.2 (Prod.mk.inj h').2.symm
          · exact h1.2.2.2.2.2.2.1 (Prod.mk.inj h').1
        rw [hC_pair] at ht ht3_C
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht ht3_C
        have hshared : mkEdge e.1 e.2 ∈ triEdges t1 ∧ mkEdge e.1 e.2 ∈ triEdges t2 := by
          have hmem_e : ∀ (s : Fin n × Fin n × Fin n) (f : Fin n × Fin n), f ∈ triDirEdges s → mkEdge f.1 f.2 ∈ triEdges s := fun s f hf => by
            dsimp [triDirEdges] at hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
            dsimp [triEdges]; rcases hf with rfl | rfl | rfl <;> simp
          rcases ht with ht1e | ht2e <;> rcases ht3_C with ht31 | ht32
          · exact absurd (ht31.trans ht1e.symm) ht3_ne_t
          · exact ⟨hmem_e t1 e (ht1e ▸ he), by rw [mkEdge_symm]; exact hmem_e t2 (e.2, e.1) (ht32 ▸ he3)⟩
          · exact ⟨by rw [mkEdge_symm]; exact hmem_e t1 (e.2, e.1) (ht31 ▸ he3), hmem_e t2 e (ht2e ▸ he)⟩
          · exact absurd (ht32.trans ht2e.symm) ht3_ne_t
        rw [hsp1.2.2.1] at hshared; rw [hsp2.2.2.1] at hshared
        simp only [Finset.mem_insert, Finset.mem_singleton] at hshared
        rcases hshared.1 with h1 | h1 | h1
        · exact hne_ab h1
        · rcases hshared.2 with h2 | h2 | h2
          · exact hne_ab (h2.trans (mkEdge_symm b a))
          · rw [h1] at h2; rw [mkEdge_eq_iff] at h2; rcases h2 with ⟨h', _⟩ | ⟨_, h'⟩ <;> [exact hab_ne.symm h'; exact hca_ne h']
          · rw [h1] at h2; rw [mkEdge_eq_iff] at h2; rcases h2 with ⟨h', _⟩ | ⟨_, h'⟩ <;> [exact hbd'_ne h'; exact hcd'_ne h']
        · rcases hshared.2 with h2 | h2 | h2
          · exact hne_ab (h2.trans (mkEdge_symm b a))
          · rw [h1] at h2; rw [mkEdge_eq_iff] at h2; rcases h2 with ⟨h', _⟩ | ⟨h', _⟩ <;> [exact hca_ne h'; exact hcd'_ne h']
          · rw [h1] at h2; rw [mkEdge_eq_iff] at h2; rcases h2 with ⟨h', _⟩ | ⟨_, h'⟩ <;> [exact hcd'_ne h'; exact had'_ne h']
      · exact hnG (hbd_in_G e (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨t, hFaces_sub C hC ht, he⟩, hopp⟩))
    have hbc_G : mink (p b) (p c) = cosh d := (mkEdge_mem_edgesG.mp (hbd_edge_G t1 ht1C (b, c)
      (by rw [hsp1.2.2.2.1]; simp [c]) (fun h => by rw [mkEdge_eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact hab_ne.symm h1; exact hca_ne h2]))).2
    have hca_G : mink (p c) (p a) = cosh d := (mkEdge_mem_edgesG.mp (hbd_edge_G t1 ht1C (c, a)
      (by rw [hsp1.2.2.2.1]; simp [c]) (fun h => by rw [mkEdge_eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hca_ne h1; exact hbc_ne.symm h1]))).2
    have had'_G : mink (p a) (p d') = cosh d := (mkEdge_mem_edgesG.mp (hbd_edge_G t2 ht2C (a, d')
      (by rw [hsp2.2.2.2.1]; simp [d']) (fun h => by rw [mkEdge_eq_iff] at h; rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact hbd'_ne.symm h2; exact hab_ne h1]))).2
    have hbd'_G : mink (p b) (p d') = cosh d := (mkEdge_mem_edgesG.mp (hbd_edge_G t2 ht2C (d', b)
      (by rw [hsp2.2.2.2.1]; simp [d']) (fun h => by rw [mkEdge_eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact had'_ne.symm h1; exact hab_ne.symm h2]))).2 |> fun h => by rwa [mink_comm] at h
    have hab_gt : cosh d < mink (p a) (p b) :=
      lt_of_le_of_ne (hsep a b hab_ne) (fun h => hab_nG (mkEdge_mem_edgesG.mpr ⟨hab_ne, h.symm⟩))
    have hrf := rhombus_angle_facts hd0 (hp a) (hp b) (hp c) (hp d') hdet1 hdet2
      (mink_comm _ _ ▸ hca_G) hbc_G had'_G hbd'_G hab_gt
    have hor_a : 0 < orient (Q d') (Q c) (Q a) := by
      rw [orient_klein (hp d') (hp c) (hp a)]
      exact div_pos hrf.1 (mul_pos (mul_pos (hp d').1 (hp c).1) (hp a).1)
    have hor_b : 0 < orient (Q c) (Q d') (Q b) := by
      rw [orient_klein (hp c) (hp d') (hp b)]
      exact div_pos hrf.2.1 (mul_pos (mul_pos (hp c).1 (hp d').1) (hp b).1)
    have hcd'_nE : mkEdge c d' ∉ edgesOf D.tris :=
      rhombus_diag_cross_not_edge D (hTin_sub ht1_in) (hTin_sub ht2_in) he1 he2 hor_a hor_b
    have hcd'_gt : cosh d < mink (p c) (p d') :=
      lt_of_le_of_ne (hsep c d' hcd'_ne) (fun h => hcd'_nE (hG_sub (mkEdge_mem_edgesG.mpr ⟨hcd'_ne, h.symm⟩)))
    obtain ⟨hphi1_lo, hphi1_hi, hphi2_lo, hphi2_hi⟩ := hrf.2.2.2.2.2.2 hcd'_gt
    let g : Fin n → ℝ := fun v => if v ∈ Finset.univ \ Vbd then charge v C else 0
    have hsum4 : ∑ v ∈ Finset.univ \ Vbd, charge v C = g a + g b + g c + g d' := by
      have h1 : ∑ v ∈ Finset.univ \ Vbd, charge v C = ∑ v ∈ Finset.univ, g v := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      have h2 : ∑ v ∈ Finset.univ, g v = ∑ v ∈ vertsOf C, g v := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
        dsimp [g]; split_ifs
        · exact hcharge_zero_of_not_vert v C hv
        · rfl
      rw [h1, h2, hverts_eq]
      rw [Finset.sum_insert (by simp [hab_ne, hca_ne.symm, had'_ne]),
          Finset.sum_insert (by simp [hbc_ne, hbd'_ne]),
          Finset.sum_insert (by simp [hcd'_ne]),
          Finset.sum_singleton]; ring
    have hg_le1 : ∀ v, g v ≤ 1 := fun v => by
      dsimp [g]; split_ifs
      · exact hcharge_le_one v C
      · norm_num
    have hg_gt_half : ∀ v, 1 / 2 < g v →
        v ∉ Vbd ∧ ∃ k : ℕ, (∑ t ∈ C, triAngleAt p t v) + (k : ℝ) * alpha d = 2 * π := by
      intro v hgv
      have hv_mem : v ∈ Finset.univ \ Vbd := by
        by_contra h; dsimp [g] at hgv; rw [if_neg h] at hgv; norm_num at hgv
      have hv_nVbd : v ∉ Vbd := (Finset.mem_sdiff.mp hv_mem).2
      have hch : 1 / 2 < charge v C := by dsimp [g] at hgv; rwa [if_pos hv_mem] at hgv
      have hF3_e : ¬ (F3 v).Nonempty := by
        intro h3; dsimp only [charge] at hch; rw [if_pos h3] at hch
        split_ifs at hch with hC3
        · have := (Finset.mem_filter.mp hC3).2.1; omega
        · norm_num at hch
      have hC_F2 : C ∈ F2 v := by
        dsimp only [charge] at hch; rw [if_neg hF3_e] at hch
        by_contra hn; rw [if_neg hn] at hch; norm_num at hch
      have hF2_card1 : (F2 v).card = 1 := by
        dsimp only [charge] at hch; rw [if_neg hF3_e, if_pos hC_F2] at hch
        have hpos : 1 ≤ (F2 v).card := Finset.card_pos.mpr ⟨C, hC_F2⟩
        by_contra hne1
        have hge2 : (2 : ℝ) ≤ ((F2 v).card : ℝ) := by exact_mod_cast (show 2 ≤ (F2 v).card by omega)
        have hle : (1 : ℝ) / ((F2 v).card : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hge2
        linarith
      have hF2_eq : F2 v = {C} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hC_F2, fun C' hC' =>
        Finset.card_le_one.mp hF2_card1.le C' hC' C hC_F2⟩
      let Tv_out := (Tin \ C).filter (fun t => v = t.1 ∨ v = t.2.1 ∨ v = t.2.2)
      have hall1 : ∀ t ∈ Tv_out, (comp t).card = 1 := fun t ht => by
        obtain ⟨ht_sdiff, hv_in⟩ := Finset.mem_filter.mp ht
        obtain ⟨ht_in, ht_nC⟩ := Finset.mem_sdiff.mp ht_sdiff
        have hge1 : 1 ≤ (comp t).card := Finset.card_pos.mpr ⟨t, hcomp_self t ht_in⟩
        have hc_mem : comp t ∈ Faces := Finset.mem_image.mpr ⟨t, ht_in, rfl⟩
        have hv_comp : v ∈ vertsOf (comp t) := Finset.mem_biUnion.mpr ⟨t, hcomp_self t ht_in, by
          simp only [Finset.mem_insert, Finset.mem_singleton]; exact hv_in⟩
        have hneC : comp t ≠ C := fun heq => ht_nC (heq ▸ hcomp_self t ht_in)
        have hne2 : (comp t).card ≠ 2 := fun h => by
          have : comp t ∈ F2 v := Finset.mem_filter.mpr ⟨hc_mem, h, hv_comp⟩
          rw [hF2_eq, Finset.mem_singleton] at this; exact hneC this
        have hlt3 : ¬ (3 ≤ (comp t).card) := fun h =>
          hF3_e ⟨comp t, Finset.mem_filter.mpr ⟨hc_mem, h, hv_comp⟩⟩
        omega
      have hsum_out : ∑ t ∈ Tin \ C, triAngleAt p t v = (Tv_out.card : ℝ) * alpha d := by
        have h1 : ∑ t ∈ Tin \ C, triAngleAt p t v = ∑ t ∈ Tv_out, triAngleAt p t v := by
          symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun t ht hnt => ?_
          simp only [Tv_out, Finset.mem_filter, ht, true_and, not_or] at hnt
          simp [triAngleAt, hnt.1, hnt.2.1, hnt.2.2]
        rw [h1, Finset.sum_congr rfl fun t ht =>
          hsingleton_angle t (Finset.mem_sdiff.mp (Finset.mem_filter.mp ht).1).1 (hall1 t ht) v (Finset.mem_filter.mp ht).2]
        rw [Finset.sum_const, nsmul_eq_mul]
      have hsplit : ∑ t ∈ Tin, triAngleAt p t v = ∑ t ∈ C, triAngleAt p t v + ∑ t ∈ Tin \ C, triAngleAt p t v := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (hFaces_sub C hC)]
      refine ⟨hv_nVbd, Tv_out.card, ?_⟩
      rw [← hsum_out, ← hsplit]; exact hv_int v hv_nVbd
    have hab_big : 1 / 2 < g a ∨ 1 / 2 < g b := by
      by_contra h; push Not at h; linarith [hg_le1 c, hg_le1 d', hsum4, hgt3]
    have hcd_big : 1 / 2 < g c ∨ 1 / 2 < g d' := by
      by_contra h; push Not at h; linarith [hg_le1 a, hg_le1 b, hsum4, hgt3]
    have htri_ang : ∀ {t : Fin n × Fin n × Fin n} {u v w : Fin n},
        (u, v) ∈ triDirEdges t → w = triOppVert t (u, v) → (t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) →
        triAngleAt p t u = hAngle (p u) (p v) (p w) ∧
        triAngleAt p t v = hAngle (p v) (p w) (p u) ∧
        triAngleAt p t w = hAngle (p w) (p u) (p v) ∧
        (hAngle (p t.1) (p t.2.1) (p t.2.2) + hAngle (p t.2.1) (p t.2.2) (p t.1) + hAngle (p t.2.2) (p t.1) (p t.2.1)) =
          hAngle (p u) (p v) (p w) + hAngle (p v) (p w) (p u) + hAngle (p w) (p u) (p v) := by
      intro t u v w huv hw hne
      obtain ⟨h12, h13, h23⟩ := hne
      have he12 : (t.1, t.2.1) ≠ (t.2.1, t.2.2) := fun h => h12 (Prod.mk.inj h).1
      have he13 : (t.1, t.2.1) ≠ (t.2.2, t.1) := fun h => h13 (Prod.mk.inj h).1
      have he23 : (t.2.1, t.2.2) ≠ (t.2.2, t.1) := fun h => h23 (Prod.mk.inj h).1
      dsimp [triDirEdges] at huv; simp only [Finset.mem_insert, Finset.mem_singleton] at huv
      rcases huv with h | h | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; subst hw
        refine ⟨by simp [triOppVert, triAngleAt],
          by simp [triOppVert, triAngleAt, h12.symm],
          by simp [triOppVert, triAngleAt, h13.symm, h23.symm],
          by simp [triOppVert]⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; subst hw
        refine ⟨by simp [triOppVert, triAngleAt, he12.symm, h12.symm],
          by simp [triOppVert, triAngleAt, he12.symm, h13.symm, h23.symm],
          by simp [triOppVert, triAngleAt, he12.symm],
          by simp [triOppVert, he12.symm]; ring⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; subst hw
        refine ⟨by simp [triOppVert, triAngleAt, he13.symm, he23.symm, h13.symm, h23.symm],
          by simp [triOppVert, triAngleAt, he13.symm, he23.symm],
          by simp [triOppVert, triAngleAt, he13.symm, he23.symm, h12.symm],
          by simp [triOppVert, he13.symm, he23.symm]; ring⟩
    have ha1 := htri_ang he1 rfl (tri_verts_ne (hTin_sub ht1_in))
    have ha2 := htri_ang he2 rfl (tri_verts_ne (hTin_sub ht2_in))
    have hsum_a : ∑ t ∈ C, triAngleAt p t a = 2 * hAngle (p a) (p b) (p c) := by
      rw [hC_pair, Finset.sum_pair ht12, ha1.1, ha2.2.1, hrf.2.2.1]; ring
    have hsum_b : ∑ t ∈ C, triAngleAt p t b = 2 * hAngle (p a) (p b) (p c) := by
      rw [hC_pair, Finset.sum_pair ht12, ha1.2.1, ha2.1, hrf.2.2.2.1, hrf.2.2.2.2.1]; ring
    have hsum_c : ∑ t ∈ C, triAngleAt p t c = hAngle (p c) (p a) (p b) := by
      have hc_nt2 : triAngleAt p t2 c = 0 := by
        have hnot : c ∉ ({t2.1, t2.2.1, t2.2.2} : Finset (Fin n)) := by
          rw [hsp2.2.2.2.2.1]; simp [hbc_ne.symm, hca_ne, show c ≠ triOppVert t2 (b, a) from hcd'_ne]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        simp [triAngleAt, hnot.1, hnot.2.1, hnot.2.2]
      rw [hC_pair, Finset.sum_pair ht12, ha1.2.2.1, hc_nt2, add_zero]
    have hsum_d' : ∑ t ∈ C, triAngleAt p t d' = hAngle (p c) (p a) (p b) := by
      have hd'_nt1 : triAngleAt p t1 d' = 0 := by
        have hnot : d' ∉ ({t1.1, t1.2.1, t1.2.2} : Finset (Fin n)) := by
          rw [hsp1.2.2.2.2.1]; simp [had'_ne.symm, hbd'_ne.symm, show d' ≠ triOppVert t1 (a, b) from hcd'_ne.symm]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        simp [triAngleAt, hnot.1, hnot.2.1, hnot.2.2]
      rw [hC_pair, Finset.sum_pair ht12, hd'_nt1, zero_add, ha2.2.2.1, hrf.2.2.2.2.2.1]
    obtain ⟨k2, hk2⟩ : ∃ k2 : ℕ, 2 * hAngle (p a) (p b) (p c) + (k2 : ℝ) * alpha d = 2 * π := by
      rcases hab_big with ha_big | hb_big
      · obtain ⟨_, k, hk⟩ := hg_gt_half a ha_big; rw [hsum_a] at hk; exact ⟨k, hk⟩
      · obtain ⟨_, k, hk⟩ := hg_gt_half b hb_big; rw [hsum_b] at hk; exact ⟨k, hk⟩
    obtain ⟨k1, hk1⟩ : ∃ k1 : ℕ, hAngle (p c) (p a) (p b) + (k1 : ℝ) * alpha d = 2 * π := by
      rcases hcd_big with hc_big | hd'_big
      · obtain ⟨_, k, hk⟩ := hg_gt_half c hc_big; rw [hsum_c] at hk; exact ⟨k, hk⟩
      · obtain ⟨_, k, hk⟩ := hg_gt_half d' hd'_big; rw [hsum_d'] at hk; exact ⟨k, hk⟩
    have hk_eq : k1 = k2 := by
      have ha_pos : 0 < alpha d := alpha_pos d
      have hdiff : ((k1 : ℝ) - (k2 : ℝ)) * alpha d = 2 * hAngle (p a) (p b) (p c) - hAngle (p c) (p a) (p b) := by linarith
      have hlt1 : (k1 : ℝ) - (k2 : ℝ) < 1 := by nlinarith only [ha_pos, hdiff, hphi1_lo, hphi1_hi, hphi2_lo, hphi2_hi]
      have hgt1 : (-1 : ℝ) < (k1 : ℝ) - (k2 : ℝ) := by nlinarith only [ha_pos, hdiff, hphi1_lo, hphi1_hi, hphi2_lo, hphi2_hi]
      have hlt' : (k1 : ℤ) - (k2 : ℤ) < 1 := by exact_mod_cast hlt1
      have hgt' : -1 < (k1 : ℤ) - (k2 : ℤ) := by exact_mod_cast hgt1
      omega
    have hang_eq : hAngle (p c) (p a) (p b) = 2 * hAngle (p a) (p b) (p c) := by
      rw [hk_eq] at hk1; linarith
    have ha4_eq : hAngle (p c) (p a) (p b) = alpha4 d :=
      rhombus_eq_angles_implies_alpha4 hd0 (hp a) (hp b) (hp c)
        (mink_comm _ _ ▸ hca_G) hbc_G hab_gt hang_eq
    rw [hC_pair, Finset.sum_pair ht12, ha1.2.2.2, ha2.2.2.2,
      hrf.2.2.1, hrf.2.2.2.1, hrf.2.2.2.2.1, hrf.2.2.2.2.2.1]
    linarith
  -- (5) PairwiseDisjoint Q_set id
  have hQ_disj : Set.PairwiseDisjoint (Q_set : Set (Finset (Fin n × Fin n × Fin n))) id :=
    hFaces_disj.subset (Finset.filter_subset _ _)
  -- (6) Every edge between Tin \ Q_set.biUnion id and Q_set.biUnion id is in EG
  have hQ_cut_G : ∀ t1 ∈ Tin \ Q_set.biUnion id, ∀ t2 ∈ Q_set.biUnion id,
      ∀ e ∈ triDirEdges t1, (e.2, e.1) ∈ triDirEdges t2 → mkEdge e.1 e.2 ∈ EG := by
    intro t1 ht1 t2 ht2 e he1 he2
    obtain ⟨ht1_in, ht1_nQ⟩ := Finset.mem_sdiff.mp ht1
    obtain ⟨C, hCQ, ht2C⟩ := Finset.mem_biUnion.mp ht2
    have hCF : C ∈ Faces := (Finset.mem_filter.mp hCQ).1
    by_contra hnG
    have hadj : diagAdj Tin EG t2 t1 :=
      ⟨hFaces_sub C hCF ht2C, ht1_in, (e.2, e.1), he2, he1, by rwa [mkEdge_symm]⟩
    obtain ⟨a0, _, hCeq⟩ := Finset.mem_image.mp hCF
    have ht1C : t1 ∈ C := by
      rw [← hCeq] at ht2C ⊢
      exact Finset.mem_filter.mpr ⟨ht1_in, (Finset.mem_filter.mp ht2C).2.tail hadj⟩
    exact ht1_nQ (Finset.mem_biUnion.mpr ⟨C, hCQ, ht1C⟩)
  -- (7) Purely triangular boundary vertices have angle sum k * alpha d
  have hbd_tri : ∀ v ∈ Vbd \ Vbd_nonTri, ∃ k : ℕ, ∑ t ∈ Tin, triAngleAt p t v = (k : ℝ) * alpha d := by
    intro v hv
    obtain ⟨hv_Vbd, hv_nNT⟩ := Finset.mem_sdiff.mp hv
    let Tv := Tin.filter (fun t => v = t.1 ∨ v = t.2.1 ∨ v = t.2.2)
    have hall1 : ∀ t ∈ Tv, (comp t).card = 1 := fun t ht => by
      obtain ⟨ht_in, hv_in⟩ := Finset.mem_filter.mp ht
      have hge1 : 1 ≤ (comp t).card := Finset.card_pos.mpr ⟨t, hcomp_self t ht_in⟩
      by_contra hne1
      have hge2 : 2 ≤ (comp t).card := by omega
      have hv_comp : v ∈ vertsOf (comp t) := Finset.mem_biUnion.mpr ⟨t, hcomp_self t ht_in, by
        simp only [Finset.mem_insert, Finset.mem_singleton]; exact hv_in⟩
      exact hv_nNT (Finset.mem_filter.mpr ⟨hv_Vbd, comp t, Finset.mem_image.mpr ⟨t, ht_in, rfl⟩, hge2, hv_comp⟩)
    refine ⟨Tv.card, ?_⟩
    have h1 : ∑ t ∈ Tin, triAngleAt p t v = ∑ t ∈ Tv, triAngleAt p t v := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun t ht hnt => ?_
      simp only [Tv, Finset.mem_filter, ht, true_and, not_or] at hnt
      simp [triAngleAt, hnt.1, hnt.2.1, hnt.2.2]
    rw [h1, Finset.sum_congr rfl fun t ht =>
      hsingleton_angle t (Finset.mem_filter.mp ht).1 (hall1 t ht) v (Finset.mem_filter.mp ht).2]
    rw [Finset.sum_const, nsmul_eq_mul]
  exact ⟨Vbd_nonTri, Q_set, hVbd_sub, hbound_4F, hbound_3FQ, hQ_area, hQ_disj, hQ_cut_G, hbd_tri⟩

set_option maxHeartbeats 1600000 in
/-- Core 2-connected H2 bound: produces (b, F, Q, B) satisfying all four triangle-square band inequalities. -/
lemma twoConn_H2_bound {n : ℕ} {d : ℝ} (hd1 : 76217 / 100000 ≤ d) (hd2 : d ≤ 76218 / 100000)
    {p : Fin n → Vec3} (hp : ∀ i, isHPoint (p i))
    (hsep : ∀ i j : Fin n, i ≠ j → cosh d ≤ mink (p i) (p j)) (h2 : twoConn p d) :
    ∃ b F Q B : ℕ,
      ((edgesG p d).card : ℝ) ≤ 3 * (n : ℝ) - 3 - (b : ℝ) - (F : ℝ) ∧
      (n : ℝ) - (b : ℝ) + (B : ℝ) ≤ 4 * (F : ℝ) ∧
      (n : ℝ) - (b : ℝ) ≤ 3 * (F : ℝ) + (Q : ℝ) ∧
      2345 * (2 * (n : ℝ) - 2 - (b : ℝ)) + 612 * (Q : ℝ) ≤
        7445 * (b : ℝ) - 138 * ((b : ℝ) - (B : ℝ)) := by
  have hd : 0 < d := by linarith
  classical
  have hn : 3 ≤ n := h2.1
  have hp_inj : Function.Injective p := by
    intro i j hij; by_contra hne
    have h1 := hsep i j hne; rw [hij, mink_self (hp j)] at h1
    linarith [one_lt_cosh_of_pos hd]
  have hnoncol := noncollinear_of_twoConn hd hp hsep h2
  obtain ⟨D, hdel⟩ := exists_delaunay_tri hn p hp hp_inj hnoncol
  have hG_sub : edgesG p d ⊆ edgesOf D.tris := fun e he => by
    obtain ⟨hlt, hm⟩ := mem_edgesG.mp he
    have hmk : mkEdge e.1 e.2 = e := by dsimp [mkEdge]; simp [hlt.le]
    rw [← hmk]
    exact contact_edge_mem_delaunay hd hp hsep D hdel hlt.ne hm
  let EG := edgesG p d
  let Tin := TinTris D.tris EG
  let Ein := edgesOf Tin
  let Bdir := hullDirEdges Tin
  let Vbd := Bdir.image Prod.fst
  obtain ⟨hTin_sub, _, hbd_in_G, hEG_sub_Ein, _, _,
    heuler_in, hdouble, _, _, _, hVbd_card⟩ := Tin_properties h2 D hG_sub
  have hbd_contact : ∀ e ∈ Bdir, mink (p e.1) (p e.2) = cosh d := fun e he =>
    (mkEdge_mem_edgesG.mp (hbd_in_G e he)).2
  obtain ⟨hv_int, hv_bd⟩ := vertex_star_angles hp h2 D hG_sub
  obtain ⟨Vbd_nonTri, Q_set, hVbd_sub, hbound_4F, hbound_3FQ, hQ_area, hQ_disj, hQ_cut_G, hbd_tri⟩ :=
    face_decomp_H2 hd1 hd2 hp hsep D hG_sub Tin hTin_sub hbd_in_G hv_int
  let T_Q := Q_set.biUnion id
  let Tin' := Tin \ T_Q
  have hTQ_sub : T_Q ⊆ Tin := by
    intro t ht; obtain ⟨C, hCQ, htC⟩ := Finset.mem_biUnion.mp ht
    exact (hQ_area C hCQ).1 htC
  have hTin'_sub : Tin' ⊆ Tin := Finset.sdiff_subset
  -- Choose finite hyperbolic circumcenter O(t) for every t ∈ Tin
  have hcirc_ex : ∀ t : Fin n × Fin n × Fin n, t ∈ Tin →
      ∃ O : Vec3, isHPoint O ∧
        mink O (p t.1) = mink O (p t.2.1) ∧ mink O (p t.1) = mink O (p t.2.2) ∧
        ∀ m : Fin n, mink O (p t.1) ≤ mink O (p m) := fun t ht =>
    Tin_finite_circumcenter hd hp hsep D hdel Tin hTin_sub hbd_contact ht
  -- Unique triangle in Tin owning each directed edge e ∈ dirEdgesOf Tin
  let tOf : Fin n × Fin n → Fin n × Fin n × Fin n := fun e =>
    if h : ∃ t ∈ Tin, e ∈ triDirEdges t then Classical.choose h else (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩)
  have htOf_spec : ∀ e ∈ dirEdgesOf Tin, tOf e ∈ Tin ∧ e ∈ triDirEdges (tOf e) := fun e he => by
    have hex : ∃ t ∈ Tin, e ∈ triDirEdges t := Finset.mem_biUnion.mp he
    rw [show tOf e = Classical.choose hex from dif_pos hex]
    exact Classical.choose_spec hex
  have htOf_eq : ∀ t ∈ Tin, ∀ e ∈ triDirEdges t, tOf e = t := fun t ht e he => by
    have hsp := htOf_spec e (Finset.mem_biUnion.mpr ⟨t, ht, he⟩)
    exact D.edge_unique e (tOf e) (hTin_sub hsp.1) t (hTin_sub ht) hsp.2 he
  have hopp_spec : ∀ t ∈ Tin, ∀ e ∈ triDirEdges t,
      let w := triOppVert t e
      0 < det3 (p e.1) (p e.2) (p w) ∧
      e.1 ≠ e.2 ∧ e.2 ≠ w ∧ w ≠ e.1 ∧
      triPsi p t e = (hAngle (p e.1) (p e.2) (p w) + hAngle (p e.2) (p w) (p e.1) - hAngle (p w) (p e.1) (p e.2)) / 2 ∧
      (∀ O : Vec3, mink O (p t.1) = mink O (p t.2.1) → mink O (p t.1) = mink O (p t.2.2) →
        mink O (p e.1) = mink O (p e.2) ∧ mink O (p e.2) = mink O (p w) ∧ mink O (p e.1) = mink O (p t.1)) := by
    intro t ht e he w
    obtain ⟨h12, h13, h23⟩ := tri_verts_ne (hTin_sub ht)
    have hcan := D.canon t (hTin_sub ht)
    have hdet0 : 0 < det3 (p t.1) (p t.2.1) (p t.2.2) := by
      have h := hcan.2.2
      rw [orient_klein (hp t.1) (hp t.2.1) (hp t.2.2)] at h
      exact (div_pos_iff_of_pos_right (mul_pos (mul_pos (hp t.1).1 (hp t.2.1).1) (hp t.2.2).1)).mp h
    have he12 : (t.1, t.2.1) ≠ (t.2.1, t.2.2) := fun h => h12 (Prod.mk.inj h).1
    have he13 : (t.1, t.2.1) ≠ (t.2.2, t.1) := fun h => h13 (Prod.mk.inj h).1
    have he23 : (t.2.1, t.2.2) ≠ (t.2.2, t.1) := fun h => h23 (Prod.mk.inj h).1
    dsimp [triDirEdges] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · refine ⟨by simpa [w, triOppVert] using hdet0, h12,
        by simp only [w, triOppVert, ↓reduceIte]; exact h23,
        by simp only [w, triOppVert, ↓reduceIte]; exact h13.symm,
        by simp [w, triOppVert, triPsi],
        fun O h1 h2 => by simp only [w, triOppVert, ↓reduceIte]; exact ⟨h1, by linarith, trivial⟩⟩
    · refine ⟨by simp only [w, triOppVert, he12.symm, ↓reduceIte]; rwa [← det3_cyc],
        h23, by simp only [w, triOppVert, he12.symm, ↓reduceIte]; exact h13.symm,
        by simp only [w, triOppVert, he12.symm, ↓reduceIte]; exact h12,
        by simp [w, triOppVert, triPsi, he12.symm],
        fun O h1 h2 => by simp only [w, triOppVert, he12.symm, ↓reduceIte]; exact ⟨by linarith, by linarith, by linarith⟩⟩
    · refine ⟨by simp only [w, triOppVert, he13.symm, he23.symm, ↓reduceIte]; rw [det3_cyc]; exact hdet0,
        h13.symm, by simp only [w, triOppVert, he13.symm, he23.symm, ↓reduceIte]; exact h12,
        by simp only [w, triOppVert, he13.symm, he23.symm, ↓reduceIte]; exact h23,
        by simp [w, triOppVert, triPsi, he13.symm, he23.symm],
        fun O h1 h2 => by simp only [w, triOppVert, he13.symm, he23.symm, ↓reduceIte]; exact ⟨by linarith, by linarith, by linarith⟩⟩
  -- Every boundary edge of Tin' is a contact edge of length d!
  let Bdir' := hullDirEdges Tin'
  have hdir'_sub : dirEdgesOf Tin' ⊆ dirEdgesOf Tin := by
    intro e he; obtain ⟨t, ht, hdt⟩ := Finset.mem_biUnion.mp he
    exact Finset.mem_biUnion.mpr ⟨t, hTin'_sub ht, hdt⟩
  have hBdir'_contact : ∀ e ∈ Bdir', mink (p e.1) (p e.2) = cosh d := by
    intro e he
    obtain ⟨he_dir', he_nopp'⟩ := Finset.mem_filter.mp he
    obtain ⟨t1, ht1', hdt1⟩ := Finset.mem_biUnion.mp he_dir'
    by_cases hopp : (e.2, e.1) ∈ dirEdgesOf Tin
    · obtain ⟨t2, ht2_in, hdt2⟩ := Finset.mem_biUnion.mp hopp
      have ht2_Q : t2 ∈ T_Q := by
        by_contra hnQ
        exact he_nopp' (Finset.mem_biUnion.mpr ⟨t2, Finset.mem_sdiff.mpr ⟨ht2_in, hnQ⟩, hdt2⟩)
      exact (mkEdge_mem_edgesG.mp (hQ_cut_G t1 ht1' t2 ht2_Q e hdt1 hdt2)).2
    · exact hbd_contact e (Finset.mem_filter.mpr ⟨hdir'_sub he_dir', hopp⟩)
  -- Boroczky edge-grouped lower bound on Tin'
  let ψE : Fin n × Fin n → ℝ := fun e => triPsi p (tOf e) e
  let TE : Fin n × Fin n → ℝ := fun e => T (hDist (p e.1) (p e.2) / 2) (ψE e)
  have hBdir'_bound : ∀ e ∈ Bdir', areaConst d * ψE e ≤ TE e := by
    intro e he
    have he_dir : e ∈ dirEdgesOf Tin := hdir'_sub (Finset.mem_filter.mp he).1
    have hsp := htOf_spec e he_dir
    have hop := hopp_spec (tOf e) hsp.1 e hsp.2
    obtain ⟨O, hO, hO12, hO13, _⟩ := hcirc_ex (tOf e) hsp.1
    obtain ⟨hOe1, hOe2, _⟩ := hop.2.2.2.2.2 O hO12 hO13
    set w := triOppVert (tOf e) e
    have hdec := tri_circumcenter_decomp hd (hp e.1) (hp e.2) (hp w) hO hop.1 hOe1 hOe2
      (hsep _ _ hop.2.1) (hsep _ _ hop.2.2.1) (hsep _ _ hop.2.2.2.1)
    have hcon : mink (p e.1) (p e.2) = cosh d := hBdir'_contact e he
    have hψ_eq : ψE e = (hAngle (p e.1) (p e.2) (p w) + hAngle (p e.2) (p w) (p e.1) - hAngle (p w) (p e.1) (p e.2)) / 2 :=
      hop.2.2.2.2.1
    have hψ_pos : 0 < ψE e := by
      rw [hψ_eq]
      exact hdec.2.2.2.2.2.1 (hcon.symm ▸ hsep _ _ hop.2.2.1) (hcon.symm ▸ hsep _ _ hop.2.2.2.1)
    have hh_ge : d / 2 ≤ hDist (p e.1) (p e.2) / 2 := by
      have hd_le : d ≤ hDist (p e.1) (p e.2) := by
        by_contra hlt; push Not at hlt
        have hltc := cosh_strictMonoOn (by simp [hDist_nonneg (hp e.1) (hp e.2)]) (by simp [hd.le]) hlt
        rw [cosh_hDist (hp e.1) (hp e.2)] at hltc
        linarith [hsep _ _ hop.2.1]
      linarith
    have hψ_lt : ψE e < π / 2 := by rw [hψ_eq]; exact (abs_lt.mp hdec.2.1.1).2
    have hb_lt : cosh (hDist (p e.1) (p e.2) / 2) * sin (ψE e) < 1 := by
      rw [hψ_eq]; exact (abs_lt.mp hdec.2.1.2.1).2
    have hR_ge : cR0 d ≤ cosh (hDist (p e.1) (p e.2) / 2) * cos (ψE e) /
        sqrt (1 - (cosh (hDist (p e.1) (p e.2) / 2) * sin (ψE e)) ^ 2) := by
      rw [hψ_eq, hdec.2.1.2.2]; exact hdec.1
    exact T_ge_areaConst hd hh_ge hψ_pos.le hψ_lt hb_lt hR_ge
  let Idir' := dirEdgesOf Tin' \ Bdir'
  let Idir'_lt := Idir'.filter (fun e => e.1 < e.2)
  have hIdir'_pair_bound : ∀ e ∈ Idir'_lt,
      areaConst d * (ψE e + ψE (e.2, e.1)) ≤ TE e + TE (e.2, e.1) := by
    intro e he
    have he_I : e ∈ Idir' := (Finset.mem_filter.mp he).1
    have he_dir' : e ∈ dirEdgesOf Tin' := (Finset.mem_sdiff.mp he_I).1
    have hopp_dir' : (e.2, e.1) ∈ dirEdgesOf Tin' := by
      by_contra hnot; exact (Finset.mem_sdiff.mp he_I).2 (Finset.mem_filter.mpr ⟨he_dir', hnot⟩)
    have hsp1 := htOf_spec e (hdir'_sub he_dir')
    have hsp2 := htOf_spec (e.2, e.1) (hdir'_sub hopp_dir')
    have hop1 := hopp_spec (tOf e) hsp1.1 e hsp1.2
    have hop2 := hopp_spec (tOf (e.2, e.1)) hsp2.1 (e.2, e.1) hsp2.2
    obtain ⟨O1, hO1, hO1_12, hO1_13, hO1_min⟩ := hcirc_ex (tOf e) hsp1.1
    obtain ⟨O2, hO2, hO2_12, hO2_13, _⟩ := hcirc_ex (tOf (e.2, e.1)) hsp2.1
    obtain ⟨hO1e1, hO1e2, hO1eq⟩ := hop1.2.2.2.2.2 O1 hO1_12 hO1_13
    obtain ⟨hO2e1, hO2e2, _⟩ := hop2.2.2.2.2.2 O2 hO2_12 hO2_13
    set w1 := triOppVert (tOf e) e
    set w2 := triOppVert (tOf (e.2, e.1)) (e.2, e.1)
    have hdec1 := tri_circumcenter_decomp hd (hp e.1) (hp e.2) (hp w1) hO1 hop1.1 hO1e1 hO1e2
      (hsep _ _ hop1.2.1) (hsep _ _ hop1.2.2.1) (hsep _ _ hop1.2.2.2.1)
    have hdec2 := tri_circumcenter_decomp hd (hp e.2) (hp e.1) (hp w2) hO2 hop2.1 hO2e1 hO2e2
      (hsep _ _ hop2.2.1) (hsep _ _ hop2.2.2.1) (hsep _ _ hop2.2.2.2.1)
    have hψ1_eq : ψE e = (hAngle (p e.1) (p e.2) (p w1) + hAngle (p e.2) (p w1) (p e.1) - hAngle (p w1) (p e.1) (p e.2)) / 2 :=
      hop1.2.2.2.2.1
    have hψ2_eq : ψE (e.2, e.1) = (hAngle (p e.2) (p e.1) (p w2) + hAngle (p e.1) (p w2) (p e.2) - hAngle (p w2) (p e.2) (p e.1)) / 2 :=
      hop2.2.2.2.2.1
    have hsum_nn : 0 ≤ ψE e + ψE (e.2, e.1) := by
      rw [hψ1_eq, hψ2_eq]
      exact delaunay_psi_sum_nonneg hd (hp e.1) (hp e.2) (hp w1) (hp w2) hO1 hO2
        hop1.1 hop2.1 hO1e1 hO1e2 hO2e1 hO2e2 (hO1eq.symm ▸ hO1_min w2)
        (hsep _ _ hop1.2.1) (hsep _ _ hop1.2.2.1) (hsep _ _ hop1.2.2.2.1)
        (hsep _ _ hop2.2.2.1) (hsep _ _ hop2.2.2.2.1)
    have hh_sym : hDist (p e.2) (p e.1) = hDist (p e.1) (p e.2) := by dsimp [hDist]; rw [mink_comm]
    have hh_ge : d / 2 ≤ hDist (p e.1) (p e.2) / 2 := by
      have hd_le : d ≤ hDist (p e.1) (p e.2) := by
        by_contra hlt; push Not at hlt
        have hltc := cosh_strictMonoOn (by simp [hDist_nonneg (hp e.1) (hp e.2)]) (by simp [hd.le]) hlt
        rw [cosh_hDist (hp e.1) (hp e.2)] at hltc
        linarith [hsep _ _ hop1.2.1]
      linarith
    have hpair := T_pair_ge_areaConst hd hh_ge
      (by rw [hψ1_eq]; exact (abs_lt.mp hdec1.2.1.1).2)
      (by rw [hψ2_eq]; exact (abs_lt.mp hdec2.2.1.1).2)
      (by rw [hψ1_eq]; exact hdec1.2.1.2.1)
      (by rw [hψ2_eq, ← hh_sym]; exact hdec2.2.1.2.1)
      (by rw [hψ1_eq, hdec1.2.1.2.2]; exact hdec1.1)
      (by rw [hψ2_eq, ← hh_sym, hdec2.2.1.2.2]; exact hdec2.1)
      hsum_nn
    dsimp [TE]; rw [hh_sym]; exact hpair
  have hsum_dir'_bound : areaConst d * (∑ e ∈ dirEdgesOf Tin', ψE e) ≤ ∑ e ∈ dirEdgesOf Tin', TE e := by
    have hBsub : Bdir' ⊆ dirEdgesOf Tin' := Finset.filter_subset _ _
    have hsplit_fn : ∀ g : Fin n × Fin n → ℝ,
        ∑ e ∈ dirEdgesOf Tin', g e = ∑ e ∈ Bdir', g e + ∑ e ∈ Idir'_lt, (g e + g (e.2, e.1)) := by
      intro g
      rw [← Finset.sum_sdiff hBsub, add_comm]
      congr 1
      change ∑ e ∈ Idir', g e = _
      let Idir'_gt := Idir'.filter (fun e => e.2 < e.1)
      have hdisj : Disjoint Idir'_lt Idir'_gt := by
        rw [Finset.disjoint_left]; intro e h1 h2
        exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hunion : Idir'_lt ∪ Idir'_gt = Idir' := by
        ext e; simp only [Finset.mem_union, Idir'_lt, Idir'_gt, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro he
          have hsp := htOf_spec e (hdir'_sub (Finset.mem_sdiff.mp he).1)
          have hne := (hopp_spec (tOf e) hsp.1 e hsp.2).2.1
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · left; exact ⟨he, hlt⟩
          · right; exact ⟨he, hgt⟩
      have hswap_sum : ∑ e ∈ Idir'_gt, g e = ∑ e ∈ Idir'_lt, g (e.2, e.1) := by
        refine (Finset.sum_bij (fun e _ => (e.2, e.1)) ?_ ?_ ?_ (fun _ _ => rfl)).symm
        · intro e he
          have he_I := (Finset.mem_filter.mp he).1
          have hlt := (Finset.mem_filter.mp he).2
          have he_dir := (Finset.mem_sdiff.mp he_I).1
          have hopp_dir : (e.2, e.1) ∈ dirEdgesOf Tin' := by
            by_contra hnot; exact (Finset.mem_sdiff.mp he_I).2 (Finset.mem_filter.mpr ⟨he_dir, hnot⟩)
          have hopp_nB : (e.2, e.1) ∉ Bdir' := fun h => (Finset.mem_filter.mp h).2 he_dir
          exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hopp_dir, hopp_nB⟩, hlt⟩
        · intro e1 _ e2 _ heq; exact Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1
        · intro e he
          have he_I := (Finset.mem_filter.mp he).1
          have hgt := (Finset.mem_filter.mp he).2
          have he_dir := (Finset.mem_sdiff.mp he_I).1
          have hopp_dir : (e.2, e.1) ∈ dirEdgesOf Tin' := by
            by_contra hnot; exact (Finset.mem_sdiff.mp he_I).2 (Finset.mem_filter.mpr ⟨he_dir, hnot⟩)
          have hopp_nB : (e.2, e.1) ∉ Bdir' := fun h => (Finset.mem_filter.mp h).2 he_dir
          exact ⟨(e.2, e.1), Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hopp_dir, hopp_nB⟩, hgt⟩, rfl⟩
      rw [← hunion, Finset.sum_union hdisj, hswap_sum, Finset.sum_add_distrib]
    rw [hsplit_fn ψE, hsplit_fn TE, mul_add, Finset.mul_sum, Finset.mul_sum]
    exact add_le_add (Finset.sum_le_sum hBdir'_bound) (Finset.sum_le_sum hIdir'_pair_bound)
  let triAngSum : Fin n × Fin n × Fin n → ℝ := fun t =>
    hAngle (p t.1) (p t.2.1) (p t.2.2) + hAngle (p t.2.1) (p t.2.2) (p t.1) + hAngle (p t.2.2) (p t.1) (p t.2.1)
  have hdisj_tri : Set.PairwiseDisjoint (Tin : Set (Fin n × Fin n × Fin n)) triDirEdges := by
    intro t1 ht1 t2 ht2 hne
    rw [Function.onFun, Finset.disjoint_left]; intro e h1 h2
    exact hne (D.edge_unique e t1 (hTin_sub ht1) t2 (hTin_sub ht2) h1 h2)
  have hdisj_tri' : Set.PairwiseDisjoint (Tin' : Set (Fin n × Fin n × Fin n)) triDirEdges :=
    hdisj_tri.subset hTin'_sub
  have hsum_ψ' : ∑ e ∈ dirEdgesOf Tin', ψE e = (∑ t ∈ Tin', triAngSum t) / 2 := by
    change ∑ e ∈ Tin'.biUnion triDirEdges, ψE e = _
    rw [Finset.sum_biUnion hdisj_tri', Finset.sum_div]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht_in : t ∈ Tin := hTin'_sub ht
    obtain ⟨h12, h13, h23⟩ := tri_verts_ne (hTin_sub ht_in)
    have he12 : (t.1, t.2.1) ≠ (t.2.1, t.2.2) := fun h => h12 (Prod.mk.inj h).1
    have he13 : (t.1, t.2.1) ≠ (t.2.2, t.1) := fun h => h13 (Prod.mk.inj h).1
    have he23 : (t.2.1, t.2.2) ≠ (t.2.2, t.1) := fun h => h23 (Prod.mk.inj h).1
    dsimp [triDirEdges]
    rw [Finset.sum_insert (by simp [he12, he13]), Finset.sum_insert (by simp [he23]), Finset.sum_singleton]
    have h1 : ψE (t.1, t.2.1) = triPsi p t (t.1, t.2.1) := by dsimp [ψE]; rw [htOf_eq t ht_in _ (by simp [triDirEdges])]
    have h2 : ψE (t.2.1, t.2.2) = triPsi p t (t.2.1, t.2.2) := by dsimp [ψE]; rw [htOf_eq t ht_in _ (by simp [triDirEdges])]
    have h3 : ψE (t.2.2, t.1) = triPsi p t (t.2.2, t.1) := by dsimp [ψE]; rw [htOf_eq t ht_in _ (by simp [triDirEdges])]
    rw [h1, h2, h3]
    simp only [triPsi, ↓reduceIte, he12.symm, he13.symm, he23.symm, triAngSum]
    ring
  have hsum_T' : 2 * ∑ e ∈ dirEdgesOf Tin', TE e = (Tin'.card : ℝ) * π - ∑ t ∈ Tin', triAngSum t := by
    change 2 * ∑ e ∈ Tin'.biUnion triDirEdges, TE e = _
    rw [Finset.sum_biUnion hdisj_tri', Finset.mul_sum]
    have hper : ∀ t ∈ Tin', 2 * ∑ e ∈ triDirEdges t, TE e = π - triAngSum t := fun t ht => by
      have ht_in : t ∈ Tin := hTin'_sub ht
      obtain ⟨h12, h13, h23⟩ := tri_verts_ne (hTin_sub ht_in)
      have he12 : (t.1, t.2.1) ≠ (t.2.1, t.2.2) := fun h => h12 (Prod.mk.inj h).1
      have he13 : (t.1, t.2.1) ≠ (t.2.2, t.1) := fun h => h13 (Prod.mk.inj h).1
      have he23 : (t.2.1, t.2.2) ≠ (t.2.2, t.1) := fun h => h23 (Prod.mk.inj h).1
      obtain ⟨O, hO, hO12, hO13, _⟩ := hcirc_ex t ht_in
      have hcan := D.canon t (hTin_sub ht_in)
      have hdet0 : 0 < det3 (p t.1) (p t.2.1) (p t.2.2) := by
        have h := hcan.2.2; rw [orient_klein (hp t.1) (hp t.2.1) (hp t.2.2)] at h
        exact (div_pos_iff_of_pos_right (mul_pos (mul_pos (hp t.1).1 (hp t.2.1).1) (hp t.2.2).1)).mp h
      have hdec := tri_circumcenter_decomp hd (hp t.1) (hp t.2.1) (hp t.2.2) hO hdet0
        hO12 (by linarith) (hsep _ _ h12) (hsep _ _ h23) (hsep _ _ h13.symm)
      dsimp [triDirEdges]
      rw [Finset.sum_insert (by simp [he12, he13]), Finset.sum_insert (by simp [he23]), Finset.sum_singleton]
      have h1 : ψE (t.1, t.2.1) = triPsi p t (t.1, t.2.1) := by dsimp [ψE]; rw [htOf_eq t ht_in _ (by simp [triDirEdges])]
      have h2 : ψE (t.2.1, t.2.2) = triPsi p t (t.2.1, t.2.2) := by dsimp [ψE]; rw [htOf_eq t ht_in _ (by simp [triDirEdges])]
      have h3 : ψE (t.2.2, t.1) = triPsi p t (t.2.2, t.1) := by dsimp [ψE]; rw [htOf_eq t ht_in _ (by simp [triDirEdges])]
      dsimp [TE]; rw [h1, h2, h3]
      simp only [triPsi, ↓reduceIte, he12.symm, he13.symm, he23.symm, triAngSum]
      have hde := hdec.2.2.2.2.1; linarith
    rw [Finset.sum_congr rfl hper, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hTin'_area : (2345 / 10000 : ℝ) * (Tin'.card : ℝ) ≤ ∑ t ∈ Tin', (π - triAngSum t) := by
    let S' := ∑ t ∈ Tin', triAngSum t
    have hS'_upper : S' ≤ 3 * alpha d * (Tin'.card : ℝ) := by
      have h1 : areaConst d * S' ≤ (Tin'.card : ℝ) * π - S' := by
        have := mul_le_mul_of_nonneg_left hsum_dir'_bound (by norm_num : (0 : ℝ) ≤ 2)
        rw [hsum_ψ', hsum_T'] at this
        linarith
      have h2 : (1 + areaConst d) * S' ≤ (Tin'.card : ℝ) * π := by linarith
      have ha_pos : 0 < alpha d := alpha_pos d
      have h1a : 1 + areaConst d = π / (3 * alpha d) := by
        dsimp [areaConst]; field_simp [ha_pos.ne']; ring
      rw [h1a] at h2
      have h3 : π * S' ≤ π * (3 * alpha d * (Tin'.card : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 3 * alpha d)
        have hl : 3 * alpha d * (π / (3 * alpha d) * S') = π * S' := by field_simp [ha_pos.ne']
        linarith
      exact le_of_mul_le_mul_left h3 pi_pos
    have hA3 : (2345 / 10000 : ℝ) ≤ π - 3 * alpha d := A3_band_ge hd1 hd2
    have h1 : (π - 3 * alpha d) * (Tin'.card : ℝ) ≤ ∑ t ∈ Tin', (π - triAngSum t) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      linarith
    exact (mul_le_mul_of_nonneg_right hA3 (Nat.cast_nonneg _)).trans h1
  -- Exact square area sum on T_Q
  have hTQ_card : T_Q.card = 2 * Q_set.card := by
    dsimp [T_Q]
    rw [Finset.card_biUnion hQ_disj]
    have : ∑ C ∈ Q_set, (id C).card = ∑ _C ∈ Q_set, 2 :=
      Finset.sum_congr rfl fun C hC => (hQ_area C hC).2.1
    rw [this, Finset.sum_const, smul_eq_mul]; ring
  have hTQ_area : ((2 * 2345 + 612) / 10000 : ℝ) * (Q_set.card : ℝ) ≤ ∑ t ∈ T_Q, (π - triAngSum t) := by
    dsimp [T_Q]
    rw [Finset.sum_biUnion hQ_disj]
    have heq : ∑ C ∈ Q_set, ∑ t ∈ id C, (π - triAngSum t) = (Q_set.card : ℝ) * (2 * π - 4 * alpha4 d) := by
      have h1 : ∀ C ∈ Q_set, ∑ t ∈ id C, (π - triAngSum t) = 2 * π - 4 * alpha4 d :=
        fun C hC => (hQ_area C hC).2.2
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    rw [heq]
    have hA4 := A4_band_ge hd1 hd2
    nlinarith [Nat.cast_nonneg (α := ℝ) Q_set.card]
  -- Combine Tin' and T_Q for full lower bound on Area(Tin)
  have hArea_lb : (2345 / 10000 : ℝ) * (Tin.card : ℝ) + (612 / 10000 : ℝ) * (Q_set.card : ℝ) ≤
      ∑ t ∈ Tin, (π - triAngSum t) := by
    have hsplit_area : ∑ t ∈ Tin, (π - triAngSum t) =
        ∑ t ∈ Tin', (π - triAngSum t) + ∑ t ∈ T_Q, (π - triAngSum t) := by
      rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hTQ_sub]
    have hcard_split : Tin'.card + 2 * Q_set.card = Tin.card := by
      have h := Finset.card_sdiff_add_card_eq_card hTQ_sub
      change Tin'.card + T_Q.card = Tin.card at h
      omega
    have hcardR : (Tin'.card : ℝ) + 2 * (Q_set.card : ℝ) = (Tin.card : ℝ) := by exact_mod_cast hcard_split
    linarith
  -- Stokes telescoping identity on Tin
  let eArea : Fin n × Fin n → ℝ := fun e => diskEdgeArea (toDisk (p e.1) (hp e.1)) (toDisk (p e.2) (hp e.2))
  have hStokes_tri : ∑ t ∈ Tin, (π - triAngSum t) = ∑ e ∈ dirEdgesOf Tin, eArea e := by
    change _ = ∑ e ∈ Tin.biUnion triDirEdges, eArea e
    rw [Finset.sum_biUnion hdisj_tri]
    refine Finset.sum_congr rfl fun t ht => ?_
    obtain ⟨h12, h13, h23⟩ := tri_verts_ne (hTin_sub ht)
    have he12 : (t.1, t.2.1) ≠ (t.2.1, t.2.2) := fun h => h12 (Prod.mk.inj h).1
    have he13 : (t.1, t.2.1) ≠ (t.2.2, t.1) := fun h => h13 (Prod.mk.inj h).1
    have he23 : (t.2.1, t.2.2) ≠ (t.2.2, t.1) := fun h => h23 (Prod.mk.inj h).1
    have hcan := D.canon t (hTin_sub ht)
    have hdet0 : 0 < det3 (p t.1) (p t.2.1) (p t.2.2) := by
      have h := hcan.2.2; rw [orient_klein (hp t.1) (hp t.2.1) (hp t.2.2)] at h
      exact (div_pos_iff_of_pos_right (mul_pos (mul_pos (hp t.1).1 (hp t.2.1).1) (hp t.2.2).1)).mp h
    dsimp [triDirEdges]
    rw [Finset.sum_insert (by simp [he12, he13]), Finset.sum_insert (by simp [he23]), Finset.sum_singleton]
    have hst := tri_area_eq_disk_edges (hp t.1) (hp t.2.1) (hp t.2.2) hdet0
    dsimp [triAngSum, eArea]; linarith
  have hStokes_bd : ∑ e ∈ dirEdgesOf Tin, eArea e = ∑ e ∈ Bdir, eArea e := by
    let Idir := dirEdgesOf Tin \ Bdir
    have hBsub : Bdir ⊆ dirEdgesOf Tin := Finset.filter_subset _ _
    rw [← Finset.sum_sdiff hBsub, add_comm]
    have hIdir_zero : ∑ e ∈ Idir, eArea e = 0 := by
      have hswap : ∑ e ∈ Idir, eArea e = ∑ e ∈ Idir, eArea (e.2, e.1) := by
        refine Finset.sum_bij (fun e _ => (e.2, e.1)) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro e he
          have he_dir := (Finset.mem_sdiff.mp he).1
          have hopp_dir : (e.2, e.1) ∈ dirEdgesOf Tin := by
            by_contra hnot; exact (Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mpr ⟨he_dir, hnot⟩)
          exact Finset.mem_sdiff.mpr ⟨hopp_dir, fun h => (Finset.mem_filter.mp h).2 he_dir⟩
        · intro e1 _ e2 _ heq; exact Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1
        · intro e he
          have he_dir := (Finset.mem_sdiff.mp he).1
          have hopp_dir : (e.2, e.1) ∈ dirEdgesOf Tin := by
            by_contra hnot; exact (Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mpr ⟨he_dir, hnot⟩)
          exact ⟨(e.2, e.1), Finset.mem_sdiff.mpr ⟨hopp_dir, fun h => (Finset.mem_filter.mp h).2 he_dir⟩, rfl⟩
      have hneg : ∑ e ∈ Idir, eArea (e.2, e.1) = -∑ e ∈ Idir, eArea e := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun e _ => diskEdgeArea_antisymm _ _
      linarith
    change ∑ e ∈ Bdir, eArea e + ∑ e ∈ Idir, eArea e = ∑ e ∈ Bdir, eArea e
    rw [hIdir_zero, add_zero]
  -- Boundary-edge pairing at each vertex v ∈ Vbd
  let prevBd : Fin n → Fin n := fun v =>
    if h : v ∈ Vbd then Classical.choose (hv_bd v h) else v
  let nextBd : Fin n → Fin n := fun v =>
    if h : v ∈ Vbd then Classical.choose (Classical.choose_spec (hv_bd v h)) else v
  have hbd_pair_spec : ∀ v ∈ Vbd,
      (prevBd v, v) ∈ Bdir ∧ (v, nextBd v) ∈ Bdir ∧
      (∀ r : Fin n, (r, v) ∈ Bdir ↔ r = prevBd v) ∧
      (∀ r : Fin n, (v, r) ∈ Bdir ↔ r = nextBd v) ∧
      0 < ∑ t ∈ Tin, triAngleAt p t v ∧
      ∑ t ∈ Tin, triAngleAt p t v ≤ 2 * π ∧
      hDir (p v) (p (prevBd v)) / (‖hDir (p v) (p (prevBd v))‖ : ℂ) =
        Complex.exp (↑(∑ t ∈ Tin, triAngleAt p t v) * Complex.I) *
          (hDir (p v) (p (nextBd v)) / (‖hDir (p v) (p (nextBd v))‖ : ℂ)) := by
    intro v hv
    dsimp only [prevBd, nextBd]
    rw [dif_pos hv, dif_pos hv]
    exact Classical.choose_spec (Classical.choose_spec (hv_bd v hv))
  have hsum_out : ∑ e ∈ Bdir, eArea e = ∑ v ∈ Vbd, eArea (v, nextBd v) := by
    symm
    refine Finset.sum_bij (fun v _ => (v, nextBd v)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro v hv; exact (hbd_pair_spec v hv).2.1
    · intro v1 _ v2 _ heq; exact (Prod.mk.inj heq).1
    · intro e he
      have hv : e.1 ∈ Vbd := Finset.mem_image.mpr ⟨e, he, rfl⟩
      refine ⟨e.1, hv, ?_⟩
      have h2 := ((hbd_pair_spec e.1 hv).2.2.2.1 e.2).mp he
      exact Prod.ext rfl h2.symm
  have hsum_in : ∑ e ∈ Bdir, eArea e = ∑ v ∈ Vbd, eArea (prevBd v, v) := by
    symm
    refine Finset.sum_bij (fun v _ => (prevBd v, v)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro v hv; exact (hbd_pair_spec v hv).1
    · intro v1 _ v2 _ heq; exact (Prod.mk.inj heq).2
    · intro e he
      have hv : e.2 ∈ Vbd := by
        -- e ∈ Bdir ⇒ (Bdir.filter (·.2 = e.2)).card > 0 ⇒ (Bdir.filter (·.1 = e.2)).card > 0 ⇒ e.2 ∈ Vbd
        have hbal := (Tin_properties h2 D hG_sub).2.2.2.2.2.1 e.2
        have hpos : 0 < (Bdir.filter (fun x => x.2 = e.2)).card :=
          Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩
        rw [hbal] at hpos
        obtain ⟨e', he'⟩ := Finset.card_pos.mp hpos
        exact Finset.mem_image.mpr ⟨e', (Finset.mem_filter.mp he').1, (Finset.mem_filter.mp he').2⟩
      refine ⟨e.2, hv, ?_⟩
      have h1 := ((hbd_pair_spec e.2 hv).2.2.1 e.1).mp he
      exact Prod.ext h1.symm rfl
  have hArea_ub : 2 * ∑ e ∈ Bdir, eArea e ≤
      (2 * 7445 / 10000 : ℝ) * (Vbd_nonTri.card : ℝ) +
      (14614 / 10000 : ℝ) * ((Vbd \ Vbd_nonTri).card : ℝ) := by
    have h2sum : 2 * ∑ e ∈ Bdir, eArea e =
        ∑ v ∈ Vbd, (eArea (prevBd v, v) + eArea (v, nextBd v)) := by
      rw [two_mul, Finset.sum_add_distrib, ← hsum_in, ← hsum_out]
    rw [h2sum, ← Finset.sum_sdiff hVbd_sub, add_comm]
    refine add_le_add ?_ ?_
    · calc ∑ v ∈ Vbd_nonTri, (eArea (prevBd v, v) + eArea (v, nextBd v))
          ≤ ∑ _v ∈ Vbd_nonTri, (2 * 7445 / 10000 : ℝ) := Finset.sum_le_sum fun v hv => by
            have hv' := hVbd_sub hv
            have hsp := hbd_pair_spec v hv'
            have h1 := (diskEdgeArea_le_of_contact (hp _) (hp _) hd (hbd_contact _ hsp.1)).trans
              (two_uVal_band_le hd1 hd2)
            have h2 := (diskEdgeArea_le_of_contact (hp _) (hp _) hd (hbd_contact _ hsp.2.1)).trans
              (two_uVal_band_le hd1 hd2)
            linarith
        _ = (2 * 7445 / 10000 : ℝ) * (Vbd_nonTri.card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    · calc ∑ v ∈ Vbd \ Vbd_nonTri, (eArea (prevBd v, v) + eArea (v, nextBd v))
          ≤ ∑ _v ∈ Vbd \ Vbd_nonTri, (14614 / 10000 : ℝ) := Finset.sum_le_sum fun v hv => by
            have hv' := (Finset.mem_sdiff.mp hv).1
            have hsp := hbd_pair_spec v hv'
            obtain ⟨k, hk_sum⟩ := hbd_tri v hv
            have hpos := hsp.2.2.2.2.1
            have hle2pi := hsp.2.2.2.2.2.1
            have hrot := hsp.2.2.2.2.2.2
            rw [hk_sum] at hpos hle2pi hrot
            obtain ⟨ha_lo, _⟩ := alpha_band_bounds hd1 hd2
            have hpi2 : π < 31416 / 10000 := by linarith [pi_lt_d4]
            have hk1 : 1 ≤ k := by
              by_contra h0; push Not at h0
              have : k = 0 := by omega
              subst this; simp at hpos
            have hk6 : k ≤ 6 := by
              by_contra h7; push Not at h7
              have hkR : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 7 ≤ k by omega)
              have : 7 * alpha d ≤ (k : ℝ) * alpha d := mul_le_mul_of_nonneg_right hkR (alpha_pos d).le
              linarith
            exact boundary_pair_area_bound hd1 hd2 (hp _) (hp _) (hp _)
              (hbd_contact _ hsp.1) (hbd_contact _ hsp.2.1) hk1 hk6 hrot
        _ = (14614 / 10000 : ℝ) * ((Vbd \ Vbd_nonTri).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
  -- Assemble all four target inequalities!
  have hTin_rel : Tin.card + Bdir.card + 2 = 2 * n := by
    change n + Tin.card = Ein.card + 1 at heuler_in
    change 3 * Tin.card + Bdir.card = 2 * Ein.card at hdouble
    omega
  have hEin_rel : Ein.card + Bdir.card + 3 = 3 * n := by
    change n + Tin.card = Ein.card + 1 at heuler_in
    change 3 * Tin.card + Bdir.card = 2 * Ein.card at hdouble
    omega
  have hEin_sdiff : (Ein \ EG).card + EG.card = Ein.card :=
    Finset.card_sdiff_add_card_eq_card hEG_sub_Ein
  have hVbd_split : (Vbd \ Vbd_nonTri).card + Vbd_nonTri.card = Vbd.card :=
    Finset.card_sdiff_add_card_eq_card hVbd_sub
  have hVbd_eq : (Vbd.card : ℝ) = (Bdir.card : ℝ) := by exact_mod_cast hVbd_card
  have hTinR : (Tin.card : ℝ) = 2 * (n : ℝ) - 2 - (Vbd.card : ℝ) := by
    have : (Tin.card : ℝ) + (Bdir.card : ℝ) + 2 = 2 * (n : ℝ) := by exact_mod_cast hTin_rel
    linarith
  have hEinR : (Ein.card : ℝ) + (Vbd.card : ℝ) + 3 = 3 * (n : ℝ) := by
    have : (Ein.card : ℝ) + (Bdir.card : ℝ) + 3 = 3 * (n : ℝ) := by exact_mod_cast hEin_rel
    linarith
  have hEG_F : ((Ein \ EG).card : ℝ) + (EG.card : ℝ) = (Ein.card : ℝ) := by exact_mod_cast hEin_sdiff
  have hVbd_spR : ((Vbd \ Vbd_nonTri).card : ℝ) + (Vbd_nonTri.card : ℝ) = (Vbd.card : ℝ) := by
    exact_mod_cast hVbd_split
  refine ⟨Vbd.card, (Ein \ EG).card, Q_set.card, Vbd_nonTri.card, ?_, ?_, ?_, ?_⟩
  · change (EG.card : ℝ) ≤ _; linarith
  · exact hbound_4F
  · exact hbound_3FQ
  · linarith [hArea_lb, hStokes_tri, hStokes_bd, hArea_ub, hTinR, hVbd_spR]

/-- Strong induction on n >= 2: every d-separated configuration on [76217/100000, 76218/100000]
satisfies the four H2 inequalities. -/
lemma H2_vec3 {d : ℝ} (hd1 : 76217 / 100000 ≤ d) (hd2 : d ≤ 76218 / 100000) :
    ∀ n : ℕ, 2 ≤ n → ∀ p : Fin n → Vec3,
      (∀ i, isHPoint (p i)) →
      (∀ i j : Fin n, i ≠ j → cosh d ≤ mink (p i) (p j)) →
      ∃ b F Q B : ℕ,
        ((edgesG p d).card : ℝ) ≤ 3 * (n : ℝ) - 3 - (b : ℝ) - (F : ℝ) ∧
        (n : ℝ) - (b : ℝ) + (B : ℝ) ≤ 4 * (F : ℝ) ∧
        (n : ℝ) - (b : ℝ) ≤ 3 * (F : ℝ) + (Q : ℝ) ∧
        2345 * (2 * (n : ℝ) - 2 - (b : ℝ)) + 612 * (Q : ℝ) ≤
          7445 * (b : ℝ) - 138 * ((b : ℝ) - (B : ℝ)) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn2 p hp hsep
    by_cases h2n : n = 2
    · subst h2n
      have hle1 : (edgesG p d).card ≤ 1 := by
        have hsub : edgesG p d ⊆ {(⟨0, by omega⟩, ⟨1, by omega⟩)} := by
          intro xy hxy
          have hlt := (mem_edgesG.mp hxy).1
          simp only [Finset.mem_singleton]
          have h1 : xy.1.val < xy.2.val := hlt
          have h2 : xy.2.val < 2 := xy.2.isLt
          exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
        exact (Finset.card_le_card hsub).trans (by simp)
      have hle1R : ((edgesG p d).card : ℝ) ≤ 1 := by exact_mod_cast hle1
      refine ⟨2, 0, 0, 0, by norm_num; linarith, by norm_num, by norm_num, by norm_num⟩
    · have hn3 : 3 ≤ n := by omega
      by_cases h2 : twoConn p d
      · exact twoConn_H2_bound hd1 hd2 hp hsep h2
      · simp only [twoConn, hn3, true_and, not_forall] at h2
        obtain ⟨w, u, v, huw, hvw, hnowalk⟩ := h2
        let step : Fin n → Fin n → Prop := fun a b => a ≠ w ∧ b ≠ w ∧ adjG p d a b
        let A : Finset (Fin n) := Finset.univ.filter (fun x => x ≠ w ∧ Relation.ReflTransGen step u x)
        let B : Finset (Fin n) := (Finset.univ.erase w) \ A
        have huA : u ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw, Relation.ReflTransGen.refl⟩
        have hvB : v ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvw, Finset.mem_univ _⟩,
          fun h => hnowalk (Finset.mem_filter.mp h).2.2⟩
        have hwA : w ∉ A := fun h => (Finset.mem_filter.mp h).2.1 rfl
        have hwB : w ∉ B := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
        have hA_sub : A ⊆ Finset.univ.erase w := fun x hx =>
          Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hx).2.1, Finset.mem_univ _⟩
        have hAB_sum : A.card + B.card + 1 = n := by
          have h1 := Finset.card_sdiff_add_card_eq_card hA_sub
          have h2 := Finset.card_erase_add_one (Finset.mem_univ w)
          simp only [Finset.card_univ, Fintype.card_fin] at h2
          change B.card + A.card = (Finset.univ.erase w).card at h1
          omega
        let S1 := insert w A
        let S2 := insert w B
        have hS1_card : S1.card = A.card + 1 := Finset.card_insert_of_notMem hwA
        have hS2_card : S2.card = B.card + 1 := Finset.card_insert_of_notMem hwB
        have hA_pos : 0 < A.card := Finset.card_pos.mpr ⟨u, huA⟩
        have hB_pos : 0 < B.card := Finset.card_pos.mpr ⟨v, hvB⟩
        have hno_cross : ∀ a ∈ A, ∀ b ∈ B, ¬ adjG p d a b := fun a ha b hb hadj => by
          have hwalk_a := (Finset.mem_filter.mp ha).2.2
          have haw := (Finset.mem_filter.mp ha).2.1
          have hbw := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hb).1).1
          exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbw,
            hwalk_a.tail ⟨haw, hbw, hadj⟩⟩)
        have hcover : edgesG p d ⊆
            (edgesG p d).filter (fun xy => xy.1 ∈ S1 ∧ xy.2 ∈ S1) ∪
            (edgesG p d).filter (fun xy => xy.1 ∈ S2 ∧ xy.2 ∈ S2) := by
          intro xy hxy
          have hG := mem_edgesG.mp hxy
          have hadj : adjG p d xy.1 xy.2 := ⟨hG.1.ne, hG.2⟩
          simp only [Finset.mem_union, Finset.mem_filter, hxy, true_and, S1, S2, Finset.mem_insert]
          by_cases h1w : xy.1 = w
          · by_cases h2A : xy.2 ∈ A
            · left; exact ⟨Or.inl h1w, Or.inr h2A⟩
            · right; exact ⟨Or.inl h1w, Or.inr (Finset.mem_sdiff.mpr
                ⟨Finset.mem_erase.mpr ⟨fun h => hG.1.ne (h1w.trans h.symm), Finset.mem_univ _⟩, h2A⟩)⟩
          · by_cases h2w : xy.2 = w
            · by_cases h1A : xy.1 ∈ A
              · left; exact ⟨Or.inr h1A, Or.inl h2w⟩
              · right; exact ⟨Or.inr (Finset.mem_sdiff.mpr
                  ⟨Finset.mem_erase.mpr ⟨h1w, Finset.mem_univ _⟩, h1A⟩), Or.inl h2w⟩
            · by_cases h1A : xy.1 ∈ A
              · by_cases h2A : xy.2 ∈ A
                · left; exact ⟨Or.inr h1A, Or.inr h2A⟩
                · exfalso; exact hno_cross xy.1 h1A xy.2
                    (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨h2w, Finset.mem_univ _⟩, h2A⟩) hadj
              · by_cases h2A : xy.2 ∈ A
                · exfalso; exact hno_cross xy.2 h2A xy.1
                    (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨h1w, Finset.mem_univ _⟩, h1A⟩)
                    ⟨hadj.1.symm, mink_comm _ _ ▸ hadj.2⟩
                · right; exact ⟨Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨h1w, Finset.mem_univ _⟩, h1A⟩),
                    Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨h2w, Finset.mem_univ _⟩, h2A⟩)⟩
        have hcard_le : (edgesG p d).card ≤
            ((edgesG p d).filter (fun xy => xy.1 ∈ S1 ∧ xy.2 ∈ S1)).card +
            ((edgesG p d).filter (fun xy => xy.1 ∈ S2 ∧ xy.2 ∈ S2)).card :=
          (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
        let p1 : Fin S1.card → Vec3 := fun i => p (S1.equivFin.symm i).1
        let p2 : Fin S2.card → Vec3 := fun i => p (S2.equivFin.symm i).1
        rw [edgesG_subset_card S1, edgesG_subset_card S2] at hcard_le
        obtain ⟨b1, F1, Q1, B1, h1_e, h1_4F, h1_3FQ, h1_area⟩ := ih S1.card (by omega) (by omega) p1
          (fun i => hp _) (fun i j hij => hsep _ _ (fun h => hij (S1.equivFin.symm.injective (Subtype.ext h))))
        obtain ⟨b2, F2, Q2, B2, h2_e, h2_4F, h2_3FQ, h2_area⟩ := ih S2.card (by omega) (by omega) p2
          (fun i => hp _) (fun i j hij => hsep _ _ (fun h => hij (S2.equivFin.symm.injective (Subtype.ext h))))
        have hleR : ((edgesG p d).card : ℝ) ≤ ((edgesG p1 d).card : ℝ) + ((edgesG p2 d).card : ℝ) := by
          exact_mod_cast hcard_le
        have hsum_n : (S1.card : ℝ) + (S2.card : ℝ) = (n : ℝ) + 1 := by
          exact_mod_cast (show S1.card + S2.card = n + 1 by omega)
        refine ⟨b1 + b2, F1 + F2, Q1 + Q2, B1 + B2, ?_, ?_, ?_, ?_⟩
        · push_cast; linarith
        · push_cast; linarith
        · push_cast; linarith
        · push_cast; linarith

end OMA.P_arxiv_2512_24832_R1_H3_R1_H2

open Real OMA.S_arxiv_2512_24832 OMA.R_arxiv_2512_24832_R1_H3_R1 OMA.P_arxiv_2512_24832_R1_H3_R1_H2

theorem OMA.solution : OMA.R_arxiv_2512_24832_R1_H3_R1.H2 := by
  classical
  intro d hd1 hd2 _ n hn
  have hd_pos : 0 < d := by linarith
  have hn2 : 2 ≤ n := by omega
  let S : Set ℕ := {e | ∃ centers : Fin n → Disk,
    (∀ (i j : Fin n), i ≠ j → d ≤ hyperbolicDistance (centers i) (centers j)) ∧
    e = {ij : Fin n × Fin n | ij.1 < ij.2 ∧
      hyperbolicDistance (centers ij.1) (centers ij.2) = d}.ncard}
  by_cases hSne : S.Nonempty
  · right
    have hSbdd : BddAbove S := by
      refine ⟨n * n, ?_⟩
      rintro e ⟨centers, _, rfl⟩
      calc {ij : Fin n × Fin n | ij.1 < ij.2 ∧ hyperbolicDistance (centers ij.1) (centers ij.2) = d}.ncard
          ≤ (Set.univ : Set (Fin n × Fin n)).ncard := Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
        _ = n * n := by simp [Set.ncard_univ]
    obtain ⟨centers, hsep_disk, hcard_eq⟩ := Nat.sSup_mem hSne hSbdd
    let p : Fin n → Vec3 := fun i => fromDisk (centers i)
    have hp : ∀ i, isHPoint (p i) := fun i => isHPoint_fromDisk (centers i)
    have hsep : ∀ i j : Fin n, i ≠ j → cosh d ≤ mink (p i) (p j) := fun i j hij => by
      have h1 := hsep_disk i j hij
      rw [hyperbolicDistance_fromDisk] at h1
      have hmono := cosh_strictMonoOn.monotoneOn (by simp [hd_pos.le])
        (arcosh_nonneg (mink_ge_one (hp i) (hp j))) h1
      rwa [cosh_arcosh (mink_ge_one (hp i) (hp j))] at hmono
    have hset_eq : {ij : Fin n × Fin n | ij.1 < ij.2 ∧ hyperbolicDistance (centers ij.1) (centers ij.2) = d} =
        (edgesG p d : Set (Fin n × Fin n)) := by
      ext ij
      change (ij.1 < ij.2 ∧ hyperbolicDistance (centers ij.1) (centers ij.2) = d) ↔ ij ∈ edgesG p d
      rw [mem_edgesG, hyperbolicDistance_fromDisk]
      constructor
      · rintro ⟨hlt, hdist⟩
        refine ⟨hlt, ?_⟩
        have := congrArg cosh hdist
        rwa [cosh_arcosh (mink_ge_one (hp ij.1) (hp ij.2))] at this
      · rintro ⟨hlt, hm⟩
        exact ⟨hlt, by rw [hm, arcosh_cosh hd_pos.le]⟩
    have hmc : maxContacts d n = (edgesG p d).card := by
      change sSup S = _
      rw [hcard_eq, hset_eq, Set.ncard_coe_finset]
    rw [hmc]
    exact H2_vec3 hd1 hd2 n hn2 p hp hsep
  · left
    change sSup S ≤ n
    rw [Set.not_nonempty_iff_eq_empty.mp hSne]
    simp
