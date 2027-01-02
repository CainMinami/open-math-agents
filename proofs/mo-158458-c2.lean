import OMAStatements.S_mo_158458_c2

namespace OMA.Proof_mo_158458_c2

open OMA.S_mo_158458_c2 MeasureTheory Real Set Filter Topology

noncomputable section

private lemma hasDerivAt_of_eq {f : ℝ → ℝ} {a b x : ℝ} (h : HasDerivAt f a x) (hab : a = b) :
    HasDerivAt f b x := hab ▸ h

private lemma hasDerivAt_congr_fun {f g : ℝ → ℝ} {a x : ℝ} (h : HasDerivAt f a x) (hfg : f = g) :
    HasDerivAt g a x := hfg ▸ h

private lemma hasFDerivAt_of_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {L₁ L₂ : E →L[ℝ] F} {x : E}
    (h : HasFDerivAt f L₁ x) (hL : L₁ = L₂) : HasFDerivAt f L₂ x := hL ▸ h

private lemma hasFDerivAt_comp_proj {n : ℕ} {f : ℝ → ℝ} {f' : ℝ} (i : Fin n) (p : Fin n → ℝ)
    (hf : HasDerivAt f f' (p i)) :
    HasFDerivAt (fun x : Fin n → ℝ => f (x i)) (f' • ContinuousLinearMap.proj (R := ℝ) i) p := by
  have h1 := hf.hasFDerivAt.comp p (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt
  refine hasFDerivAt_of_eq h1 ?_
  ext v
  simp
  ring

/-! ### Ball helpers (not claimed: the shadow area and the width of a closed ball are special
cases of PaperLib's `ConvexBody.projArea_closedBall` and `Convex.width_closedBall`) -/

private lemma norm_sq_space (x : Space) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

private lemma norm_sq_plane (w : Plane) :
    ‖w‖ ^ 2 = (w 0) ^ 2 + (w 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma inner_space (x y : Space) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply]
  simp [Fin.sum_univ_three, mul_comm]

private lemma inner_plane (x y : Plane) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply]
  simp [Fin.sum_univ_two, mul_comm]

private lemma project_sub (x y : Space) : project (x - y) = project x - project y := by
  ext i
  fin_cases i <;> rfl

private lemma project_add (x y : Space) : project (x + y) = project x + project y := by
  ext i
  fin_cases i <;> rfl

private lemma project_smul (c : ℝ) (x : Space) : project (c • x) = c • project x := by
  ext i
  fin_cases i <;> rfl

private lemma norm_project_le (x : Space) : ‖project x‖ ≤ ‖x‖ := by
  have h1 : ‖project x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_plane, norm_sq_space]
    have h0 : (project x) 0 = x 0 := rfl
    have h1' : (project x) 1 = x 1 := rfl
    rw [h0, h1']
    nlinarith [sq_nonneg (x 2)]
  nlinarith [norm_nonneg (project x), norm_nonneg x]

private lemma linearIsometryEquiv_image_closedBall (frame : Space ≃ₗᵢ[ℝ] Space) (c : Space) (r : ℝ) :
    frame '' Metric.closedBall c r = Metric.closedBall (frame c) r := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm, ← map_sub, frame.norm_map]
    rwa [Metric.mem_closedBall, dist_eq_norm] at hx
  · intro hy
    refine ⟨frame.symm y, ?_, frame.apply_symm_apply y⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hy ⊢
    have h : ‖frame.symm y - c‖ = ‖y - frame c‖ := by
      rw [← frame.norm_map, map_sub, frame.apply_symm_apply]
    rwa [h]

private lemma project_image_closedBall (y : Space) (r : ℝ) :
    project '' Metric.closedBall y r = Metric.closedBall (project y) r := by
  ext w
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm, ← project_sub]
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    exact (norm_project_le (x - y)).trans hx
  · intro hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    let x : Space := WithLp.toLp 2 ![w 0, w 1, y 2]
    refine ⟨x, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm]
      have hsq : ‖x - y‖ ^ 2 = ‖w - project y‖ ^ 2 := by
        rw [norm_sq_space, norm_sq_plane]
        have hx0 : (x - y) 0 = w 0 - (project y) 0 := rfl
        have hx1 : (x - y) 1 = w 1 - (project y) 1 := rfl
        have hx2 : (x - y) 2 = 0 := sub_self (y 2)
        have hw0 : (w - project y) 0 = w 0 - (project y) 0 := rfl
        have hw1 : (w - project y) 1 = w 1 - (project y) 1 := rfl
        rw [hx0, hx1, hx2, hw0, hw1]
        ring
      have hnorm : ‖x - y‖ = ‖w - project y‖ := by
        nlinarith [norm_nonneg (x - y), norm_nonneg (w - project y)]
      rwa [hnorm]
    · ext i
      fin_cases i <;> rfl

/-- Shadow area of a closed ball. Not claimed: this is the case `d = 3` of PaperLib's
`ConvexBody.projArea_closedBall` (google-deepmind/formal-papers); kept as a helper, unused below. -/
private lemma volume_project_frame_closedBall (c : Space) (r : ℝ) (hr : 0 ≤ r)
    (frame : Space ≃ₗᵢ[ℝ] Space) :
    volume ((project ∘ frame) '' Metric.closedBall c r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [Set.image_comp, linearIsometryEquiv_image_closedBall, project_image_closedBall]
  rw [EuclideanSpace.volume_closedBall]
  have hcard : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
  rw [hcard]
  have hgamma : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by
    have h2 : (2 : ℝ) / 2 + 1 = 2 := by norm_num
    rw [h2, show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    simp
  have hsqrt : √Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_nonneg
  have hcast : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
  rw [hcast, hgamma, hsqrt, div_one, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (by positivity)]
  rw [mul_comm]

/-- Width of a closed ball. Not claimed: a special case of PaperLib's `Convex.width_closedBall`;
kept as a helper, used below to show that the body is not a ball. -/
private lemma dirWidth_closedBall (c : Space) (r : ℝ) (hr : 0 ≤ r)
    (u : Space) (hu : ‖u‖ = 1) :
    dirWidth (Metric.closedBall c r) u = 2 * r := by
  have h_le : ∀ x ∈ Metric.closedBall c r,
      inner ℝ c u - r ≤ inner ℝ x u ∧ inner ℝ x u ≤ inner ℝ c u + r := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    have hcs : |inner ℝ (x - c) u| ≤ r := by
      calc
        |inner ℝ (x - c) u| ≤ ‖x - c‖ * ‖u‖ := abs_real_inner_le_norm (x - c) u
        _ = ‖x - c‖ := by rw [hu, mul_one]
        _ ≤ r := hx
    rw [inner_sub_left, abs_le] at hcs
    constructor <;> linarith
  have h_plus_mem : c + r • u ∈ Metric.closedBall c r := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
      Real.norm_of_nonneg hr]
  have h_minus_mem : c - r • u ∈ Metric.closedBall c r := by
    rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hu,
      mul_one, Real.norm_of_nonneg hr]
  have h_uu : inner ℝ u u = 1 := by
    rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have h_plus_val : inner ℝ (c + r • u) u = inner ℝ c u + r := by
    rw [inner_add_left, inner_smul_left, h_uu]
    simp
  have h_minus_val : inner ℝ (c - r • u) u = inner ℝ c u - r := by
    rw [inner_sub_left, inner_smul_left, h_uu]
    simp
  have hSup : sSup ((fun x : Space => inner ℝ x u) '' Metric.closedBall c r) = inner ℝ c u + r := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨c + r • u, h_plus_mem, h_plus_val⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (h_le x hx).2
  have hInf : sInf ((fun x : Space => inner ℝ x u) '' Metric.closedBall c r) = inner ℝ c u - r := by
    apply IsLeast.csInf_eq
    refine ⟨⟨c - r • u, h_minus_mem, h_minus_val⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (h_le x hx).1
  unfold dirWidth
  rw [hSup, hInf]
  ring

/-! ### Part 1: Explicit Smooth Strictly Convex Rotational Body of Constant Brightness -/

private def eps : ℝ := 1 / 10

private def fPoly (t : ℝ) : ℝ := 1 + (eps / 2) * (5 * t ^ 3 - 3 * t)

private def qPoly (t : ℝ) : ℝ := 1 + eps * t ^ 3

private def rho (t : ℝ) : ℝ := fPoly t / Real.sqrt (qPoly t)

private def R (φ : ℝ) : ℝ := Real.sin φ * Real.sqrt (qPoly (Real.cos φ))

private def zFunc (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, rho s

private def Z (φ : ℝ) : ℝ := zFunc (Real.cos φ)

private def h0 (t : ℝ) : ℝ :=
  (1 - t ^ 2) * Real.sqrt (qPoly t) + t * zFunc t

private def vVec (φ θ : ℝ) : Space :=
  WithLp.toLp 2 ![Real.sin φ * Real.cos θ, Real.sin φ * Real.sin θ, Real.cos φ]

private def XVec (φ θ : ℝ) : Space :=
  WithLp.toLp 2 ![R φ * Real.cos θ, R φ * Real.sin θ, Z φ]

private def KBody : Set Space :=
  { x : Space | ∀ v : Space, ‖v‖ = 1 → inner ℝ x v ≤ h0 (v 2) }

/-! #### Elementary Bounds and Derivatives -/

private lemma qPoly_ge_one_fifth {t : ℝ} (ht : t ∈ Icc (-2 : ℝ) 2) :
    (1 / 5 : ℝ) ≤ qPoly t := by
  unfold qPoly eps
  have h1 : -2 ≤ t := ht.1
  have h2 : t ≤ 2 := ht.2
  have h3 : -8 ≤ t ^ 3 := by nlinarith [sq_nonneg t]
  linarith

private lemma qPoly_pos_of_Icc2 {t : ℝ} (ht : t ∈ Icc (-2 : ℝ) 2) :
    0 < qPoly t := by
  linarith [qPoly_ge_one_fifth ht]

private lemma qPoly_bounds {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    (9 / 10 : ℝ) ≤ qPoly t ∧ qPoly t ≤ 11 / 10 := by
  unfold qPoly eps
  have h1 : -1 ≤ t := ht.1
  have h2 : t ≤ 1 := ht.2
  have h3 : -1 ≤ t ^ 3 := by nlinarith [sq_nonneg t]
  have h4 : t ^ 3 ≤ 1 := by nlinarith [sq_nonneg t]
  constructor <;> linarith

private lemma sqrt_qPoly_bounds {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    (9 / 10 : ℝ) ≤ Real.sqrt (qPoly t) ∧ Real.sqrt (qPoly t) ≤ 11 / 10 := by
  obtain ⟨hlo, hhi⟩ := qPoly_bounds ht
  constructor
  · rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  · rw [Real.sqrt_le_left (by norm_num)]
    linarith

private lemma fPoly_bounds {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    (9 / 10 : ℝ) ≤ fPoly t ∧ fPoly t ≤ 11 / 10 := by
  unfold fPoly eps
  have h1 : 0 ≤ t + 1 := by linarith [ht.1]
  have h2 : 0 ≤ 1 - t := by linarith [ht.2]
  have hlo : 0 ≤ (t + 1) * (5 * (t - 1 / 2) ^ 2 + 3 / 4) := by positivity
  have hhi : 0 ≤ (1 - t) * (5 * (t + 1 / 2) ^ 2 + 3 / 4) := by positivity
  constructor <;> linarith

private lemma rho_bounds {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    (4 / 5 : ℝ) ≤ rho t ∧ rho t ≤ 5 / 4 := by
  unfold rho
  obtain ⟨hflo, hfhi⟩ := fPoly_bounds ht
  obtain ⟨hqlo, hqhi⟩ := sqrt_qPoly_bounds ht
  have hqpos : 0 < Real.sqrt (qPoly t) := by linarith
  constructor
  · rw [le_div_iff₀ hqpos]
    linarith
  · rw [div_le_iff₀ hqpos]
    linarith

private lemma rho_continuousOn_Icc2 : ContinuousOn rho (Icc (-2 : ℝ) 2) := by
  unfold rho fPoly qPoly eps
  apply ContinuousOn.div
  · fun_prop
  · fun_prop
  · intro t ht
    exact ne_of_gt (Real.sqrt_pos.mpr (qPoly_pos_of_Icc2 ht))

private lemma hasDerivAt_qPoly (t : ℝ) :
    HasDerivAt qPoly (3 * eps * t ^ 2) t := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * t ^ 2) t := by
    simpa using hasDerivAt_pow 3 t
  have h2 := (h1.const_mul eps).const_add 1
  exact hasDerivAt_of_eq (hasDerivAt_congr_fun h2 rfl) (by ring)

private lemma hasDerivAt_sqrt_qPoly {t : ℝ} (ht : 0 < qPoly t) :
    HasDerivAt (fun x => Real.sqrt (qPoly x))
      (3 * eps * t ^ 2 / (2 * Real.sqrt (qPoly t))) t := by
  exact (hasDerivAt_qPoly t).sqrt (ne_of_gt ht)

private lemma hasDerivAt_zFunc {t : ℝ} (ht : t ∈ Ioo (-2 : ℝ) 2) :
    HasDerivAt zFunc (rho t) t := by
  unfold zFunc
  have hsub : Set.uIcc (0 : ℝ) t ⊆ Icc (-2 : ℝ) 2 := by
    intro s hs
    rw [Set.mem_uIcc] at hs
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith [ht.1, ht.2]
  have hint : IntervalIntegrable rho volume 0 t :=
    (rho_continuousOn_Icc2.mono hsub).intervalIntegrable
  have hcontAt : ContinuousAt rho t :=
    rho_continuousOn_Icc2.continuousAt (Icc_mem_nhds ht.1 ht.2)
  have hsm : StronglyMeasurableAtFilter rho (𝓝 t) volume :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
      (rho_continuousOn_Icc2.mono Ioo_subset_Icc_self) t ht
  exact intervalIntegral.integral_hasDerivAt_right hint hsm hcontAt

private lemma cos_mem_Icc1 (φ : ℝ) : Real.cos φ ∈ Icc (-1 : ℝ) 1 :=
  ⟨Real.neg_one_le_cos φ, Real.cos_le_one φ⟩

private lemma cos_mem_Ioo2 (φ : ℝ) : Real.cos φ ∈ Ioo (-2 : ℝ) 2 := by
  have h := cos_mem_Icc1 φ
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private lemma hasDerivAt_R (φ : ℝ) :
    HasDerivAt R (rho (Real.cos φ) * Real.cos φ) φ := by
  have hqpos : 0 < qPoly (Real.cos φ) :=
    qPoly_pos_of_Icc2 ⟨by linarith [Real.neg_one_le_cos φ], by linarith [Real.cos_le_one φ]⟩
  have hsq : HasDerivAt (fun x => Real.sqrt (qPoly (Real.cos x)))
      (3 * eps * Real.cos φ ^ 2 / (2 * Real.sqrt (qPoly (Real.cos φ))) * (-Real.sin φ)) φ :=
    (hasDerivAt_sqrt_qPoly hqpos).comp φ (Real.hasDerivAt_cos φ)
  have hprod := (Real.hasDerivAt_sin φ).mul hsq
  refine hasDerivAt_of_eq (hasDerivAt_congr_fun hprod rfl) ?_
  have hsq_ne : Real.sqrt (qPoly (Real.cos φ)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hqpos)
  have hsq_sq : Real.sqrt (qPoly (Real.cos φ)) ^ 2 = qPoly (Real.cos φ) :=
    Real.sq_sqrt hqpos.le
  have hsin2 : Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 := Real.sin_sq φ
  unfold rho fPoly
  field_simp [hsq_ne]
  rw [hsq_sq, hsin2]
  unfold qPoly
  ring

private lemma hasDerivAt_Z (φ : ℝ) :
    HasDerivAt Z (-rho (Real.cos φ) * Real.sin φ) φ := by
  have h := (hasDerivAt_zFunc (cos_mem_Ioo2 φ)).comp φ (Real.hasDerivAt_cos φ)
  exact hasDerivAt_of_eq (hasDerivAt_congr_fun h rfl) (by ring)

private lemma hasDerivAt_h0 {t : ℝ} (ht : t ∈ Ioo (-2 : ℝ) 2) :
    HasDerivAt h0 (zFunc t - t * Real.sqrt (qPoly t)) t := by
  have hqpos : 0 < qPoly t := qPoly_pos_of_Icc2 ⟨ht.1.le, ht.2.le⟩
  have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have h1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * t) t :=
    hasDerivAt_of_eq (hsq.const_sub 1) (by ring)
  have h2 := h1.mul (hasDerivAt_sqrt_qPoly hqpos)
  have h3 := (hasDerivAt_id t).mul (hasDerivAt_zFunc ht)
  have hsum := h2.add h3
  refine hasDerivAt_of_eq (hasDerivAt_congr_fun hsum rfl) ?_
  have hsq_ne : Real.sqrt (qPoly t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hqpos)
  have hsq_sq : Real.sqrt (qPoly t) ^ 2 = 1 + eps * t ^ 3 := Real.sq_sqrt hqpos.le
  unfold rho fPoly
  simp only [id_eq]
  field_simp [hsq_ne]
  linear_combination (-2 * t) * hsq_sq

private lemma h0_continuousOn_Icc1 : ContinuousOn h0 (Icc (-1 : ℝ) 1) := by
  intro t ht
  have ht2 : t ∈ Ioo (-2 : ℝ) 2 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact (hasDerivAt_h0 ht2).continuousAt.continuousWithinAt

private lemma zFunc_bounds {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    (4 / 5 : ℝ) * t ^ 2 ≤ t * zFunc t ∧ |zFunc t| ≤ 5 / 4 := by
  have hint_0t : ∀ a b : ℝ, a ∈ Icc (-1 : ℝ) 1 → b ∈ Icc (-1 : ℝ) 1 → a ≤ b →
      (4 / 5 : ℝ) * (b - a) ≤ ∫ s in a..b, rho s ∧ ∫ s in a..b, rho s ≤ (5 / 4 : ℝ) * (b - a) := by
    intro a b ha hb hab
    have hsub : Icc a b ⊆ Icc (-1 : ℝ) 1 := fun s hs => ⟨le_trans ha.1 hs.1, le_trans hs.2 hb.2⟩
    have hsub2 : uIcc a b ⊆ Icc (-2 : ℝ) 2 := by
      rw [uIcc_of_le hab]
      exact hsub.trans (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    have hint : IntervalIntegrable rho volume a b :=
      (rho_continuousOn_Icc2.mono hsub2).intervalIntegrable
    constructor
    · have hle := intervalIntegral.integral_mono_on hab intervalIntegrable_const hint
        (fun s hs => (rho_bounds (hsub hs)).1)
      simp only [intervalIntegral.integral_const, smul_eq_mul] at hle
      linarith
    · have hle := intervalIntegral.integral_mono_on hab hint intervalIntegrable_const
        (fun s hs => (rho_bounds (hsub hs)).2)
      simp only [intervalIntegral.integral_const, smul_eq_mul] at hle
      linarith
  unfold zFunc
  rcases le_total 0 t with ht0 | ht0
  · obtain ⟨hlo, hhi⟩ := hint_0t 0 t ⟨by norm_num, by norm_num⟩ ht ht0
    constructor
    · nlinarith [ht.2]
    · rw [abs_le]
      constructor <;> nlinarith [ht.2]
  · obtain ⟨hlo, hhi⟩ := hint_0t t 0 ht ⟨by norm_num, by norm_num⟩ ht0
    rw [intervalIntegral.integral_symm]
    constructor
    · nlinarith [ht.1]
    · rw [abs_le]
      constructor <;> nlinarith [ht.1]

private lemma h0_bounds {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    (4 / 5 : ℝ) ≤ h0 t ∧ h0 t ≤ 3 := by
  unfold h0
  obtain ⟨hqlo, hqhi⟩ := sqrt_qPoly_bounds ht
  obtain ⟨hzsq, hzabs⟩ := zFunc_bounds ht
  have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have ht1 : |t| ≤ 1 := abs_le.mpr ht
  have htz : |t * zFunc t| ≤ 5 / 4 := by
    rw [abs_mul]
    nlinarith [abs_nonneg t, abs_nonneg (zFunc t)]
  rw [abs_le] at htz
  constructor
  · nlinarith
  · nlinarith [sq_nonneg t]

/-! #### Unit Sphere Parametrization, Strict Convexity, and First-Variation Uniqueness -/

private lemma norm_vVec (φ θ : ℝ) : ‖vVec φ θ‖ = 1 := by
  have hsq : ‖vVec φ θ‖ ^ 2 = 1 := by
    rw [norm_sq_space]
    have h0 : (vVec φ θ) 0 = Real.sin φ * Real.cos θ := rfl
    have h1 : (vVec φ θ) 1 = Real.sin φ * Real.sin θ := rfl
    have h2 : (vVec φ θ) 2 = Real.cos φ := rfl
    rw [h0, h1, h2]
    have hcs1 := Real.sin_sq_add_cos_sq θ
    have hcs2 := Real.sin_sq_add_cos_sq φ
    nlinarith
  nlinarith [norm_nonneg (vVec φ θ)]

private lemma exists_vVec_of_norm_eq_one {v : Space} (hv : ‖v‖ = 1) :
    ∃ φ ∈ Icc (0 : ℝ) Real.pi, ∃ θ ∈ Icc (-Real.pi) Real.pi, v = vVec φ θ := by
  have hsq : (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 = 1 := by
    have := norm_sq_space v
    rw [hv, one_pow] at this
    linarith
  have hv2 : v 2 ∈ Icc (-1 : ℝ) 1 := by
    constructor <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  let φ := Real.arccos (v 2)
  have hφ : φ ∈ Icc (0 : ℝ) Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hcosφ : Real.cos φ = v 2 := Real.cos_arccos hv2.1 hv2.2
  have hsinφ_nn : 0 ≤ Real.sin φ := Real.sin_nonneg_of_mem_Icc hφ
  have hsinφ_sq : Real.sin φ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
    have := Real.sin_sq_add_cos_sq φ
    rw [hcosφ] at this
    linarith
  by_cases hsin0 : Real.sin φ = 0
  · refine ⟨φ, hφ, 0, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
    have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    ext i
    fin_cases i
    · change v 0 = Real.sin φ * Real.cos 0; rw [hv0, hsin0]; ring
    · change v 1 = Real.sin φ * Real.sin 0; rw [hv1, hsin0]; ring
    · change v 2 = Real.cos φ; exact hcosφ.symm
  · have hsin_pos : 0 < Real.sin φ := lt_of_le_of_ne hsinφ_nn (Ne.symm hsin0)
    let c := v 0 / Real.sin φ
    let s := v 1 / Real.sin φ
    have hcs : c ^ 2 + s ^ 2 = 1 := by
      dsimp [c, s]
      field_simp [hsin_pos.ne']
      linarith
    have hc : c ∈ Icc (-1 : ℝ) 1 := by
      constructor <;> nlinarith [sq_nonneg s]
    let θ := if 0 ≤ s then Real.arccos c else -Real.arccos c
    have hθ : θ ∈ Icc (-Real.pi) Real.pi := by
      dsimp [θ]
      split_ifs
      · exact ⟨by linarith [Real.arccos_nonneg c, Real.pi_pos], Real.arccos_le_pi c⟩
      · exact ⟨by linarith [Real.arccos_le_pi c], by linarith [Real.arccos_nonneg c, Real.pi_pos]⟩
    have hcosθ : Real.cos θ = c := by
      dsimp [θ]
      split_ifs
      · exact Real.cos_arccos hc.1 hc.2
      · rw [Real.cos_neg, Real.cos_arccos hc.1 hc.2]
    have hsinθ : Real.sin θ = s := by
      have h1mc : 1 - c ^ 2 = s ^ 2 := by linarith
      dsimp [θ]
      split_ifs with hs
      · rw [Real.sin_arccos, h1mc, Real.sqrt_sq hs]
      · push Not at hs
        rw [Real.sin_neg, Real.sin_arccos, h1mc, Real.sqrt_sq_eq_abs, abs_of_neg hs, neg_neg]
    refine ⟨φ, hφ, θ, hθ, ?_⟩
    ext i
    fin_cases i
    · change v 0 = Real.sin φ * Real.cos θ
      rw [hcosθ]; dsimp [c]; field_simp [hsin_pos.ne']
    · change v 1 = Real.sin φ * Real.sin θ
      rw [hsinθ]; dsimp [s]; field_simp [hsin_pos.ne']
    · change v 2 = Real.cos φ; exact hcosφ.symm

private lemma eq_zero_of_cos_eq_one_of_abs_lt_two_pi {d : ℝ}
    (hd : d ∈ Ioo (-2 * Real.pi) (2 * Real.pi)) (hcos : Real.cos d = 1) : d = 0 := by
  have hpos : ∀ x : ℝ, 0 < x → x < 2 * Real.pi → Real.cos x < 1 := by
    intro x hx0 hx2
    rcases le_or_gt x Real.pi with hle | hgt
    · have h := Real.strictAntiOn_cos (left_mem_Icc.mpr Real.pi_pos.le) ⟨hx0.le, hle⟩ hx0
      simpa using h
    · have h1 : 0 < 2 * Real.pi - x := by linarith
      have h2 : 2 * Real.pi - x ≤ Real.pi := by linarith
      have h := Real.strictAntiOn_cos (left_mem_Icc.mpr Real.pi_pos.le) ⟨h1.le, h2⟩ h1
      have hceq : Real.cos (2 * Real.pi - x) = Real.cos x := by
        rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]
        ring
      rw [hceq, Real.cos_zero] at h
      exact h
  rcases lt_trichotomy d 0 with hlt | rfl | hgt
  · have h := hpos (-d) (by linarith) (by linarith [hd.1])
    rw [Real.cos_neg] at h
    linarith
  · rfl
  · have h := hpos d hgt hd.2
    linarith

private lemma vVec_injOn {φ₁ φ₂ θ₁ θ₂ : ℝ}
    (hφ₁ : φ₁ ∈ Ioo (0 : ℝ) Real.pi) (hφ₂ : φ₂ ∈ Ioo (0 : ℝ) Real.pi)
    (hθ₁ : θ₁ ∈ Ioo (-Real.pi) Real.pi) (hθ₂ : θ₂ ∈ Ioo (-Real.pi) Real.pi)
    (heq : vVec φ₁ θ₁ = vVec φ₂ θ₂) : φ₁ = φ₂ ∧ θ₁ = θ₂ := by
  have hcosφ : Real.cos φ₁ = Real.cos φ₂ := congr_arg (fun x : Space => x 2) heq
  have hφeq : φ₁ = φ₂ := Real.injOn_cos (Ioo_subset_Icc_self hφ₁) (Ioo_subset_Icc_self hφ₂) hcosφ
  subst hφeq
  have hsin_pos : 0 < Real.sin φ₁ := Real.sin_pos_of_pos_of_lt_pi hφ₁.1 hφ₁.2
  have h0 : Real.sin φ₁ * Real.cos θ₁ = Real.sin φ₁ * Real.cos θ₂ :=
    congr_arg (fun x : Space => x 0) heq
  have h1 : Real.sin φ₁ * Real.sin θ₁ = Real.sin φ₁ * Real.sin θ₂ :=
    congr_arg (fun x : Space => x 1) heq
  have hcosθ : Real.cos θ₁ = Real.cos θ₂ := mul_left_cancel₀ hsin_pos.ne' h0
  have hsinθ : Real.sin θ₁ = Real.sin θ₂ := mul_left_cancel₀ hsin_pos.ne' h1
  have hcos_sub : Real.cos (θ₁ - θ₂) = 1 := by
    rw [Real.cos_sub, hcosθ, hsinθ]
    have := Real.sin_sq_add_cos_sq θ₂
    nlinarith
  have hd : θ₁ - θ₂ ∈ Ioo (-2 * Real.pi) (2 * Real.pi) :=
    ⟨by linarith [hθ₁.1, hθ₂.2], by linarith [hθ₁.2, hθ₂.1]⟩
  exact ⟨rfl, sub_eq_zero.mp (eq_zero_of_cos_eq_one_of_abs_lt_two_pi hd hcos_sub)⟩

private lemma inner_XVec_vVec (φ₁ θ₁ φ₂ θ₂ : ℝ) :
    inner ℝ (XVec φ₁ θ₁) (vVec φ₂ θ₂) =
      R φ₁ * Real.sin φ₂ * Real.cos (θ₁ - θ₂) + Z φ₁ * Real.cos φ₂ := by
  rw [inner_space]
  have hx0 : (XVec φ₁ θ₁) 0 = R φ₁ * Real.cos θ₁ := rfl
  have hx1 : (XVec φ₁ θ₁) 1 = R φ₁ * Real.sin θ₁ := rfl
  have hx2 : (XVec φ₁ θ₁) 2 = Z φ₁ := rfl
  have hv0 : (vVec φ₂ θ₂) 0 = Real.sin φ₂ * Real.cos θ₂ := rfl
  have hv1 : (vVec φ₂ θ₂) 1 = Real.sin φ₂ * Real.sin θ₂ := rfl
  have hv2 : (vVec φ₂ θ₂) 2 = Real.cos φ₂ := rfl
  rw [hx0, hx1, hx2, hv0, hv1, hv2, Real.cos_sub]
  ring

private lemma R_mul_sin_add_Z_mul_cos (φ : ℝ) :
    R φ * Real.sin φ + Z φ * Real.cos φ = h0 (Real.cos φ) := by
  unfold R Z h0
  have h1 : Real.sin φ * Real.sqrt (qPoly (Real.cos φ)) * Real.sin φ =
      Real.sin φ ^ 2 * Real.sqrt (qPoly (Real.cos φ)) := by ring
  rw [h1, Real.sin_sq]
  ring

private lemma inner_XVec_vVec_self (φ θ : ℝ) :
    inner ℝ (XVec φ θ) (vVec φ θ) = h0 (Real.cos φ) := by
  rw [inner_XVec_vVec, sub_self, Real.cos_zero, mul_one]
  exact R_mul_sin_add_Z_mul_cos φ

private lemma inner_XVec_vVec_lt {φ₁ φ₂ θ₁ θ₂ : ℝ}
    (hφ₁ : φ₁ ∈ Icc (0 : ℝ) Real.pi) (hφ₂ : φ₂ ∈ Icc (0 : ℝ) Real.pi)
    (hne : vVec φ₁ θ₁ ≠ vVec φ₂ θ₂) :
    inner ℝ (XVec φ₁ θ₁) (vVec φ₂ θ₂) < h0 (Real.cos φ₂) := by
  let g : ℝ → ℝ := fun φ => R φ * Real.sin φ₂ + Z φ * Real.cos φ₂
  have hg_deriv : ∀ φ : ℝ, HasDerivAt g (rho (Real.cos φ) * Real.sin (φ₂ - φ)) φ := by
    intro φ
    have h1 := (hasDerivAt_R φ).mul_const (Real.sin φ₂)
    have h2 := (hasDerivAt_Z φ).mul_const (Real.cos φ₂)
    refine hasDerivAt_of_eq (hasDerivAt_congr_fun (h1.add h2) rfl) ?_
    rw [Real.sin_sub]
    ring
  have hg_at : g φ₂ = h0 (Real.cos φ₂) := R_mul_sin_add_Z_mul_cos φ₂
  have hR_nn : 0 ≤ R φ₁ :=
    mul_nonneg (Real.sin_nonneg_of_mem_Icc hφ₁) (Real.sqrt_nonneg _)
  have hsin₂_nn : 0 ≤ Real.sin φ₂ := Real.sin_nonneg_of_mem_Icc hφ₂
  have hcs : inner ℝ (XVec φ₁ θ₁) (vVec φ₂ θ₂) ≤ g φ₁ := by
    rw [inner_XVec_vVec]
    dsimp [g]
    have h1 : Real.cos (θ₁ - θ₂) ≤ 1 := Real.cos_le_one _
    have h2 : 0 ≤ R φ₁ * Real.sin φ₂ := mul_nonneg hR_nn hsin₂_nn
    nlinarith
  rcases lt_trichotomy φ₁ φ₂ with hlt | rfl | hgt
  · have hcont : ContinuousOn g (Icc φ₁ φ₂) :=
      fun t _ => (hg_deriv t).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ :=
      exists_hasDerivAt_eq_slope g (fun φ => rho (Real.cos φ) * Real.sin (φ₂ - φ))
        hlt hcont (fun t _ => hg_deriv t)
    have hsin_pos : 0 < Real.sin (φ₂ - c) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hc.2]) (by linarith [hc.1, hφ₁.1, hφ₂.2])
    have hrho_pos : 0 < rho (Real.cos c) := by linarith [(rho_bounds (cos_mem_Icc1 c)).1]
    have hderiv_pos : 0 < (g φ₂ - g φ₁) / (φ₂ - φ₁) := hslope ▸ mul_pos hrho_pos hsin_pos
    have hsub_pos : 0 < g φ₂ - g φ₁ := by
      have := mul_pos hderiv_pos (sub_pos.mpr hlt)
      rwa [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at this
    linarith
  · have hsin_ne : Real.sin φ₁ ≠ 0 := by
      intro h0
      apply hne
      ext i
      fin_cases i
      · change Real.sin φ₁ * Real.cos θ₁ = Real.sin φ₁ * Real.cos θ₂; simp [h0]
      · change Real.sin φ₁ * Real.sin θ₁ = Real.sin φ₁ * Real.sin θ₂; simp [h0]
      · rfl
    have hsin_pos : 0 < Real.sin φ₁ := lt_of_le_of_ne hsin₂_nn (Ne.symm hsin_ne)
    have hR_pos : 0 < R φ₁ := by
      unfold R
      exact mul_pos hsin_pos (Real.sqrt_pos.mpr (by linarith [(qPoly_bounds (cos_mem_Icc1 φ₁)).1]))
    have hcs_lt : Real.cos (θ₁ - θ₂) < 1 := by
      have hid : (Real.cos θ₁ - Real.cos θ₂) ^ 2 + (Real.sin θ₁ - Real.sin θ₂) ^ 2 =
          2 - 2 * Real.cos (θ₁ - θ₂) := by
        rw [Real.cos_sub]
        have h1 := Real.sin_sq_add_cos_sq θ₁
        have h2 := Real.sin_sq_add_cos_sq θ₂
        nlinarith
      by_contra hge
      push Not at hge
      have hcos_eq : Real.cos θ₁ = Real.cos θ₂ := by
        nlinarith [sq_nonneg (Real.cos θ₁ - Real.cos θ₂), sq_nonneg (Real.sin θ₁ - Real.sin θ₂)]
      have hsin_eq : Real.sin θ₁ = Real.sin θ₂ := by
        nlinarith [sq_nonneg (Real.cos θ₁ - Real.cos θ₂), sq_nonneg (Real.sin θ₁ - Real.sin θ₂)]
      apply hne
      ext i
      fin_cases i
      · change Real.sin φ₁ * Real.cos θ₁ = Real.sin φ₁ * Real.cos θ₂; rw [hcos_eq]
      · change Real.sin φ₁ * Real.sin θ₁ = Real.sin φ₁ * Real.sin θ₂; rw [hsin_eq]
      · rfl
    rw [inner_XVec_vVec, ← hg_at]
    dsimp [g]
    have hprod_pos : 0 < R φ₁ * Real.sin φ₁ := mul_pos hR_pos hsin_pos
    nlinarith
  · have hcont : ContinuousOn g (Icc φ₂ φ₁) :=
      fun t _ => (hg_deriv t).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ :=
      exists_hasDerivAt_eq_slope g (fun φ => rho (Real.cos φ) * Real.sin (φ₂ - φ))
        hgt hcont (fun t _ => hg_deriv t)
    have hsin_neg : Real.sin (φ₂ - c) < 0 := by
      have hpos : 0 < Real.sin (c - φ₂) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hc.1]) (by linarith [hc.2, hφ₂.1, hφ₁.2])
      have hneg : Real.sin (φ₂ - c) = -Real.sin (c - φ₂) := by
        rw [← Real.sin_neg]; congr 1; ring
      linarith
    have hrho_pos : 0 < rho (Real.cos c) := by linarith [(rho_bounds (cos_mem_Icc1 c)).1]
    have hderiv_neg : (g φ₁ - g φ₂) / (φ₁ - φ₂) < 0 :=
      hslope ▸ mul_neg_of_pos_of_neg hrho_pos hsin_neg
    have hsub_neg : g φ₁ - g φ₂ < 0 := by
      have := mul_neg_of_neg_of_pos hderiv_neg (sub_pos.mpr hgt)
      rwa [div_mul_cancel₀ _ (sub_pos.mpr hgt).ne'] at this
    linarith

private lemma XVec_mem_KBody {φ : ℝ} (hφ : φ ∈ Icc (0 : ℝ) Real.pi) (θ : ℝ) :
    XVec φ θ ∈ KBody := by
  intro v hv
  obtain ⟨φ₂, hφ₂, θ₂, _, rfl⟩ := exists_vVec_of_norm_eq_one hv
  have hv2 : (vVec φ₂ θ₂) 2 = Real.cos φ₂ := rfl
  rw [hv2]
  by_cases heq : vVec φ θ = vVec φ₂ θ₂
  · rw [← heq]
    have hcos_eq : Real.cos φ = Real.cos φ₂ := congr_arg (fun x : Space => x 2) heq
    rw [← hcos_eq]
    exact le_of_eq (inner_XVec_vVec_self φ θ)
  · exact le_of_lt (inner_XVec_vVec_lt hφ hφ₂ heq)

private lemma inner_perp_of_mem_KBody_of_inner_eq {x v w : Space}
    (hx : x ∈ KBody) (hv : ‖v‖ = 1) (heq : inner ℝ x v = h0 (v 2))
    (hw : ‖w‖ = 1) (hperp : inner ℝ w v = 0) :
    inner ℝ x w = (zFunc (v 2) - v 2 * Real.sqrt (qPoly (v 2))) * w 2 := by
  let γ : ℝ → Space := fun t => Real.cos t • v + Real.sin t • w
  have hγ_norm : ∀ t : ℝ, ‖γ t‖ = 1 := by
    intro t
    have hsq : ‖γ t‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      dsimp [γ]
      rw [inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
        inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right]
      have hvv : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
      have hww : inner ℝ w w = 1 := by rw [real_inner_self_eq_norm_sq, hw, one_pow]
      have hvw : inner ℝ v w = 0 := by rw [real_inner_comm]; exact hperp
      simp only [conj_trivial, hvv, hww, hvw, hperp]
      have := Real.sin_sq_add_cos_sq t
      nlinarith
    nlinarith [norm_nonneg (γ t)]
  let g : ℝ → ℝ := fun t => h0 ((γ t) 2) - inner ℝ x (γ t)
  have hg_nn : ∀ t : ℝ, 0 ≤ g t := by
    intro t
    dsimp [g]
    linarith [hx (γ t) (hγ_norm t)]
  have hg_zero : g 0 = 0 := by
    dsimp [g, γ]
    simp [heq]
  have hmin : IsLocalMin g 0 := by
    refine Filter.Eventually.of_forall (fun t => ?_)
    rw [hg_zero]
    exact hg_nn t
  have hderiv0 : deriv g 0 = 0 := hmin.deriv_eq_zero
  have hv2_mem : v 2 ∈ Ioo (-2 : ℝ) 2 := by
    have hsq := norm_sq_space v
    rw [hv, one_pow] at hsq
    constructor <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hγ2_eq : (fun t => (γ t) 2) = fun t => Real.cos t * v 2 + Real.sin t * w 2 := by
    funext t; rfl
  have hγ2_deriv : HasDerivAt (fun t => (γ t) 2) (w 2) 0 := by
    have h1 := ((Real.hasDerivAt_cos 0).mul_const (v 2)).add
      ((Real.hasDerivAt_sin 0).mul_const (w 2))
    exact hasDerivAt_of_eq (hasDerivAt_congr_fun h1 hγ2_eq.symm) (by simp)
  have hh0_deriv : HasDerivAt (fun t => h0 ((γ t) 2))
      ((zFunc (v 2) - v 2 * Real.sqrt (qPoly (v 2))) * w 2) 0 := by
    have h0' : (γ 0) 2 = v 2 := by rw [congr_fun hγ2_eq 0]; simp
    have hbase : HasDerivAt h0 (zFunc ((γ 0) 2) - (γ 0) 2 * Real.sqrt (qPoly ((γ 0) 2))) ((γ 0) 2) :=
      hasDerivAt_h0 (h0' ▸ hv2_mem)
    exact hasDerivAt_of_eq (hasDerivAt_congr_fun (hbase.comp 0 hγ2_deriv) rfl) (by rw [h0'])
  have hlin_eq : (fun t => inner ℝ x (γ t)) =
      fun t => Real.cos t * inner ℝ x v + Real.sin t * inner ℝ x w := by
    funext t
    dsimp [γ]
    rw [inner_add_right, inner_smul_right, inner_smul_right]
  have hlin_deriv : HasDerivAt (fun t => inner ℝ x (γ t)) (inner ℝ x w) 0 := by
    have h1 := ((Real.hasDerivAt_cos 0).mul_const (inner ℝ x v)).add
      ((Real.hasDerivAt_sin 0).mul_const (inner ℝ x w))
    exact hasDerivAt_of_eq (hasDerivAt_congr_fun h1 hlin_eq.symm) (by simp)
  have hg_has : HasDerivAt g
      ((zFunc (v 2) - v 2 * Real.sqrt (qPoly (v 2))) * w 2 - inner ℝ x w) 0 :=
    hh0_deriv.sub hlin_deriv
  have hsub0 := hg_has.deriv
  linarith

private lemma eq_XVec_of_mem_KBody_of_inner_eq {x : Space} {φ θ : ℝ}
    (hx : x ∈ KBody) (hφ : φ ∈ Icc (0 : ℝ) Real.pi)
    (heq : inner ℝ x (vVec φ θ) = h0 (Real.cos φ)) :
    x = XVec φ θ := by
  let v := vVec φ θ
  let y := x - XVec φ θ
  have hv : ‖v‖ = 1 := norm_vVec φ θ
  have hv2 : v 2 = Real.cos φ := rfl
  have hx0 : XVec φ θ ∈ KBody := XVec_mem_KBody hφ θ
  have hx0_eq : inner ℝ (XVec φ θ) v = h0 (v 2) := inner_XVec_vVec_self φ θ
  have hyv : inner ℝ y v = 0 := by
    dsimp [y]
    rw [inner_sub_left, heq, ← hv2, hx0_eq, sub_self]
  by_contra hne
  have hy_ne : y ≠ 0 := sub_ne_zero.mpr hne
  have hynorm : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
  let w := (‖y‖⁻¹ : ℝ) • y
  have hw : ‖w‖ = 1 := by
    dsimp [w]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hynorm), inv_mul_cancel₀ hynorm.ne']
  have hperp : inner ℝ w v = 0 := by
    dsimp [w]
    rw [inner_smul_left, conj_trivial, hyv, mul_zero]
  have h1 := inner_perp_of_mem_KBody_of_inner_eq hx hv (hv2 ▸ heq) hw hperp
  have h2 := inner_perp_of_mem_KBody_of_inner_eq hx0 hv hx0_eq hw hperp
  have hyw : inner ℝ y w = 0 := by
    dsimp [y]
    rw [inner_sub_left, h1, h2, sub_self]
  have hyw' : inner ℝ y w = ‖y‖ := by
    dsimp [w]
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hynorm.ne']
  linarith

/-! #### Compactness, Convexity, Interior, Non-Constant-Width, Non-Ball -/

private lemma convex_KBody : Convex ℝ KBody := by
  intro x hx y hy a b ha hb hab v hv
  rw [inner_add_left, inner_smul_left, inner_smul_left]
  simp only [conj_trivial]
  have hxv := hx v hv
  have hyv := hy v hv
  calc
    a * inner ℝ x v + b * inner ℝ y v
        ≤ a * h0 (v 2) + b * h0 (v 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hxv ha) (mul_le_mul_of_nonneg_left hyv hb)
    _ = (a + b) * h0 (v 2) := by ring
    _ = h0 (v 2) := by rw [hab, one_mul]

private lemma isClosed_KBody : IsClosed KBody := by
  have heq : KBody = ⋂ v ∈ Metric.sphere (0 : Space) 1, { x : Space | inner ℝ x v ≤ h0 (v 2) } := by
    ext x
    simp [KBody]
  rw [heq]
  refine isClosed_biInter (fun v _ => ?_)
  exact isClosed_le (continuous_id.inner continuous_const) continuous_const

private lemma KBody_subset_closedBall : KBody ⊆ Metric.closedBall (0 : Space) 3 := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_cases hx0 : x = 0
  · rw [hx0, norm_zero]; norm_num
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let v : Space := (‖x‖⁻¹ : ℝ) • x
    have hv : ‖v‖ = 1 := by
      dsimp [v]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    have hv2 : v 2 ∈ Icc (-1 : ℝ) 1 := by
      have hsq := norm_sq_space v
      rw [hv, one_pow] at hsq
      constructor <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have hle := hx v hv
    have hxv : inner ℝ x v = ‖x‖ := by
      dsimp [v]
      rw [inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hpos.ne']
    linarith [(h0_bounds hv2).2]

private lemma isCompact_KBody : IsCompact KBody :=
  Metric.isCompact_of_isClosed_isBounded isClosed_KBody
    (Metric.isBounded_closedBall.subset KBody_subset_closedBall)

private lemma ball_subset_KBody : Metric.ball (0 : Space) (4 / 5) ⊆ KBody := by
  intro x hx v hv
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hv2 : v 2 ∈ Icc (-1 : ℝ) 1 := by
    have hsq := norm_sq_space v
    rw [hv, one_pow] at hsq
    constructor <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hcs : inner ℝ x v ≤ ‖x‖ := by
    have := (abs_le.mp (abs_real_inner_le_norm x v)).2
    rwa [hv, mul_one] at this
  linarith [(h0_bounds hv2).1]

private lemma interior_KBody_nonempty : (interior KBody).Nonempty := by
  refine ⟨0, ?_⟩
  exact interior_maximal ball_subset_KBody Metric.isOpen_ball (by simp)

private lemma dirWidth_KBody {u : Space} (hu : ‖u‖ = 1) :
    dirWidth KBody u = h0 (u 2) + h0 (-u 2) := by
  obtain ⟨φ₁, hφ₁, θ₁, _, hu1⟩ := exists_vVec_of_norm_eq_one hu
  have hneg : ‖-u‖ = 1 := by rwa [norm_neg]
  obtain ⟨φ₂, hφ₂, θ₂, _, hu2⟩ := exists_vVec_of_norm_eq_one hneg
  have hSup : sSup ((fun x : Space => inner ℝ x u) '' KBody) = h0 (u 2) := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨XVec φ₁ θ₁, XVec_mem_KBody hφ₁ θ₁, ?_⟩, ?_⟩
    · rw [hu1]
      exact inner_XVec_vVec_self φ₁ θ₁
    · rintro _ ⟨x, hx, rfl⟩
      exact hx u hu
  have hInf : sInf ((fun x : Space => inner ℝ x u) '' KBody) = -h0 (-u 2) := by
    apply IsLeast.csInf_eq
    refine ⟨⟨XVec φ₂ θ₂, XVec_mem_KBody hφ₂ θ₂, ?_⟩, ?_⟩
    · have h1 : inner ℝ (XVec φ₂ θ₂) (-u) = h0 ((-u) 2) := by
        rw [hu2]
        exact inner_XVec_vVec_self φ₂ θ₂
      rw [inner_neg_right] at h1
      have h2 : (-u) 2 = -u 2 := rfl
      rw [h2] at h1
      linarith
    · rintro _ ⟨x, hx, rfl⟩
      have h1 := hx (-u) hneg
      rw [inner_neg_right] at h1
      have h2 : (-u) 2 = -u 2 := rfl
      rw [h2] at h1
      linarith
  unfold dirWidth
  rw [hSup, hInf]
  ring

private def e1Vec : Space := WithLp.toLp 2 ![1, 0, 0]
private def e3Vec : Space := WithLp.toLp 2 ![0, 0, 1]

private lemma norm_e1Vec : ‖e1Vec‖ = 1 := by
  have hsq : ‖e1Vec‖ ^ 2 = 1 := by
    rw [norm_sq_space]
    have h0 : e1Vec 0 = 1 := rfl
    have h1 : e1Vec 1 = 0 := rfl
    have h2 : e1Vec 2 = 0 := rfl
    rw [h0, h1, h2]; norm_num
  nlinarith [norm_nonneg e1Vec]

private lemma norm_e3Vec : ‖e3Vec‖ = 1 := by
  have hsq : ‖e3Vec‖ ^ 2 = 1 := by
    rw [norm_sq_space]
    have h0 : e3Vec 0 = 0 := rfl
    have h1 : e3Vec 1 = 0 := rfl
    have h2 : e3Vec 2 = 1 := rfl
    rw [h0, h1, h2]; norm_num
  nlinarith [norm_nonneg e3Vec]

private lemma dirWidth_KBody_e1Vec : dirWidth KBody e1Vec = 2 := by
  rw [dirWidth_KBody norm_e1Vec]
  have h00 : e1Vec 2 = 0 := rfl
  rw [h00, neg_zero]
  unfold h0 qPoly zFunc
  norm_num

private lemma poly_le_inv_sqrt {u : ℝ} (hu : u ∈ Icc (-1 / 10 : ℝ) (1 / 10)) :
    1 - u / 2 + 3 / 8 * u ^ 2 - 5 / 16 * u ^ 3 ≤ 1 / Real.sqrt (1 + u) := by
  set p := 1 - u / 2 + 3 / 8 * u ^ 2 - 5 / 16 * u ^ 3
  have h1u : 0 < 1 + u := by linarith [hu.1]
  have hsqpos : 0 < Real.sqrt (1 + u) := Real.sqrt_pos.mpr h1u
  have hp_pos : 0 ≤ p := by
    dsimp [p]
    have h2 : u ^ 3 ≤ 1 / 1000 := by nlinarith [hu.1, hu.2, sq_nonneg u]
    nlinarith [hu.2, sq_nonneg u]
  have hdiff : 1 - p ^ 2 * (1 + u) =
      u ^ 4 * ((35 / 64 - 7 / 32 * u) + u ^ 2 * (35 / 256 - 25 / 256 * u)) := by
    dsimp [p]; ring
  have hle1 : p ^ 2 * (1 + u) ≤ 1 := by
    have hA : 0 ≤ 35 / 64 - 7 / 32 * u := by linarith [hu.2]
    have hB : 0 ≤ 35 / 256 - 25 / 256 * u := by linarith [hu.2]
    have hC : 0 ≤ u ^ 4 * ((35 / 64 - 7 / 32 * u) + u ^ 2 * (35 / 256 - 25 / 256 * u)) := by
      positivity
    linarith
  rw [le_div_iff₀ hsqpos]
  have hsq_le : (p * Real.sqrt (1 + u)) ^ 2 ≤ 1 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h1u.le]
    linarith
  nlinarith [mul_nonneg hp_pos hsqpos.le]

private lemma dirWidth_KBody_e3Vec_gt_two : 2 < dirWidth KBody e3Vec := by
  rw [dirWidth_KBody norm_e3Vec]
  have h03 : e3Vec 2 = 1 := rfl
  rw [h03]
  have hh1 : h0 1 = zFunc 1 := by unfold h0; ring
  have hhm1 : h0 (-1) = -zFunc (-1) := by unfold h0; ring
  rw [hh1, hhm1]
  have hint_pos : IntervalIntegrable rho volume 0 1 :=
    (rho_continuousOn_Icc2.mono (fun s hs => by
      rw [uIcc_of_le (by norm_num)] at hs
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)).intervalIntegrable
  have hint_neg : IntervalIntegrable (fun s => rho (-s)) volume 0 1 := by
    have hcont : ContinuousOn (fun s => rho (-s)) (Icc (0 : ℝ) 1) :=
      rho_continuousOn_Icc2.comp continuousOn_neg (fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩)
    exact (hcont.mono (by rw [uIcc_of_le (by norm_num)])).intervalIntegrable
  have hsum_eq : zFunc 1 + -zFunc (-1) = ∫ s in (0 : ℝ)..1, (rho s + rho (-s)) := by
    unfold zFunc
    have hcomp : -∫ s in (0 : ℝ)..(-1 : ℝ), rho s = ∫ s in (0 : ℝ)..1, rho (-s) := by
      rw [intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := (1 : ℝ))]
      simp only [neg_zero]
      rw [intervalIntegral.integral_symm, neg_neg]
    rw [intervalIntegral.integral_add hint_pos hint_neg]
    linarith
  rw [hsum_eq]
  let lb : ℝ → ℝ := fun s =>
    2 + 3 / 4 * (eps * s ^ 3) ^ 2
      - (eps / 2 * (5 * s ^ 3 - 3 * s)) * (eps * s ^ 3)
      - 5 / 8 * (eps / 2 * (5 * s ^ 3 - 3 * s)) * (eps * s ^ 3) ^ 3
  have hpt : ∀ s ∈ Icc (0 : ℝ) 1, lb s ≤ rho s + rho (-s) := by
    intro s hs
    let u := eps * s ^ 3
    let a := eps / 2 * (5 * s ^ 3 - 3 * s)
    have hs1 : s ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
    have hns1 : -s ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hu_mem : u ∈ Icc (-1 / 10 : ℝ) (1 / 10) := by
      dsimp [u, eps]
      have h1 : 0 ≤ s ^ 3 := pow_nonneg hs.1 3
      have h2 : s ^ 3 ≤ 1 := by nlinarith [hs.1, hs.2, sq_nonneg s]
      constructor <;> linarith
    have hnu_mem : -u ∈ Icc (-1 / 10 : ℝ) (1 / 10) := ⟨by linarith [hu_mem.2], by linarith [hu_mem.1]⟩
    have hp1 := poly_le_inv_sqrt hu_mem
    have hp2 := poly_le_inv_sqrt hnu_mem
    have hfa1 : 0 ≤ 1 + a := by
      have hf := (fPoly_bounds hs1).1
      have heq : fPoly s = 1 + a := rfl
      linarith
    have hfa2 : 0 ≤ 1 - a := by
      have hf := (fPoly_bounds hns1).1
      have heq : fPoly (-s) = 1 - a := by unfold fPoly; dsimp [a]; ring
      linarith
    have hrho1 : rho s = (1 + a) * (1 / Real.sqrt (1 + u)) := by
      unfold rho fPoly qPoly; dsimp [a, u]; ring
    have hrho2 : rho (-s) = (1 - a) * (1 / Real.sqrt (1 + -u)) := by
      have hq_neg : qPoly (-s) = 1 + -u := by unfold qPoly; dsimp [u]; ring
      unfold rho
      rw [hq_neg]
      unfold fPoly; dsimp [a]; ring
    have hmul1 := mul_le_mul_of_nonneg_left hp1 hfa1
    have hmul2 := mul_le_mul_of_nonneg_left hp2 hfa2
    have halg : lb s =
        (1 + a) * (1 - u / 2 + 3 / 8 * u ^ 2 - 5 / 16 * u ^ 3) +
        (1 - a) * (1 - (-u) / 2 + 3 / 8 * (-u) ^ 2 - 5 / 16 * (-u) ^ 3) := by
      dsimp [lb, a, u]; ring
    linarith
  have hlb_eq : lb = fun s : ℝ =>
      2 + (3 / 200 : ℝ) * s ^ 4 - (7 / 400 : ℝ) * s ^ 6
        + (15 / 160000 : ℝ) * s ^ 10 - (25 / 160000 : ℝ) * s ^ 12 := by
    funext s
    dsimp [lb, eps]
    ring
  have hlb_int : ∫ s in (0 : ℝ)..1, lb s = 2 + 71 / 143000 := by
    rw [hlb_eq]
    have hc1 : IntervalIntegrable (fun _ : ℝ => (2 : ℝ)) volume 0 1 := intervalIntegrable_const
    have hc2 : IntervalIntegrable (fun s : ℝ => (3 / 200 : ℝ) * s ^ 4) volume 0 1 :=
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    have hc3 : IntervalIntegrable (fun s : ℝ => (7 / 400 : ℝ) * s ^ 6) volume 0 1 :=
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    have hc4 : IntervalIntegrable (fun s : ℝ => (15 / 160000 : ℝ) * s ^ 10) volume 0 1 :=
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    have hc5 : IntervalIntegrable (fun s : ℝ => (25 / 160000 : ℝ) * s ^ 12) volume 0 1 :=
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    rw [intervalIntegral.integral_sub (hc1.add hc2 |>.sub hc3 |>.add hc4) hc5,
      intervalIntegral.integral_add (hc1.add hc2 |>.sub hc3) hc4,
      intervalIntegral.integral_sub (hc1.add hc2) hc3,
      intervalIntegral.integral_add hc1 hc2]
    simp only [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  have hlb_integrable : IntervalIntegrable lb volume 0 1 :=
    Continuous.intervalIntegrable (by dsimp [lb]; fun_prop) 0 1
  have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    hlb_integrable (hint_pos.add hint_neg) hpt
  linarith

private lemma exists_dirWidth_ne :
    ∃ u v : Space, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ dirWidth KBody u ≠ dirWidth KBody v := by
  refine ⟨e1Vec, e3Vec, norm_e1Vec, norm_e3Vec, ?_⟩
  rw [dirWidth_KBody_e1Vec]
  exact ne_of_lt dirWidth_KBody_e3Vec_gt_two

private lemma not_closedBall_KBody (c : Space) (r : ℝ) :
    KBody ≠ Metric.closedBall c r := by
  intro heq
  rcases lt_or_ge r 0 with hr | hr
  · have h0 : (0 : Space) ∈ KBody := ball_subset_KBody (by simp)
    rw [heq, Metric.closedBall_eq_empty.mpr hr] at h0
    exact h0
  · have h1 := dirWidth_closedBall c r hr e1Vec norm_e1Vec
    have h3 := dirWidth_closedBall c r hr e3Vec norm_e3Vec
    rw [← heq, dirWidth_KBody_e1Vec] at h1
    rw [← heq] at h3
    linarith [dirWidth_KBody_e3Vec_gt_two]

/-! #### Section 5: Constant Projection Area Equal to Pi -/

private lemma volume_coord_eq_zero {n : ℕ} (i : Fin n) (c : ℝ) :
    volume ({ p : Fin n → ℝ | p i = c } : Set (Fin n → ℝ)) = 0 := by
  let K : Submodule ℝ (Fin n → ℝ) := LinearMap.ker (LinearMap.proj (R := ℝ) i)
  have hK_ne : K ≠ ⊤ := by
    intro htop
    have hmem : (Function.update (0 : Fin n → ℝ) i 1) ∈ K := by
      rw [htop]; trivial
    have h1 : (Function.update (0 : Fin n → ℝ) i 1) i = 0 := hmem
    simp at h1
  have hK0 : volume (K : Set (Fin n → ℝ)) = 0 :=
    Measure.addHaar_submodule volume K hK_ne
  let a : Fin n → ℝ := Function.update 0 i c
  have hpre : { p : Fin n → ℝ | p i = c } = (fun p => p - a) ⁻¹' (K : Set (Fin n → ℝ)) := by
    ext p
    simp only [mem_ofPred_eq, mem_preimage, SetLike.mem_coe, K, LinearMap.mem_ker,
      LinearMap.proj_apply, Pi.sub_apply, a, Function.update_self, sub_eq_zero]
  rw [hpre]
  have hmp := measurePreserving_sub_right (volume : Measure (Fin n → ℝ)) a
  rw [hmp.measure_preimage (Submodule.closed_of_finiteDimensional K).measurableSet.nullMeasurableSet]
  exact hK0

/-! ##### 5.1 Symmetry Reduction to Canonical Frames -/

private def rotZFun (γ : ℝ) (x : Space) : Space :=
  WithLp.toLp 2 ![x 0 * Real.cos γ - x 1 * Real.sin γ, x 0 * Real.sin γ + x 1 * Real.cos γ, x 2]

private def rotZ (γ : ℝ) : Space ≃ₗᵢ[ℝ] Space where
  toFun := rotZFun γ
  invFun := rotZFun (-γ)
  map_add' x y := by
    ext i; fin_cases i
    · change (x 0 + y 0) * Real.cos γ - (x 1 + y 1) * Real.sin γ =
        (x 0 * Real.cos γ - x 1 * Real.sin γ) + (y 0 * Real.cos γ - y 1 * Real.sin γ); ring
    · change (x 0 + y 0) * Real.sin γ + (x 1 + y 1) * Real.cos γ =
        (x 0 * Real.sin γ + x 1 * Real.cos γ) + (y 0 * Real.sin γ + y 1 * Real.cos γ); ring
    · rfl
  map_smul' c x := by
    ext i; fin_cases i
    · change (c * x 0) * Real.cos γ - (c * x 1) * Real.sin γ =
        c * (x 0 * Real.cos γ - x 1 * Real.sin γ); ring
    · change (c * x 0) * Real.sin γ + (c * x 1) * Real.cos γ =
        c * (x 0 * Real.sin γ + x 1 * Real.cos γ); ring
    · rfl
  left_inv x := by
    ext i; fin_cases i
    · change (x 0 * Real.cos γ - x 1 * Real.sin γ) * Real.cos (-γ) -
        (x 0 * Real.sin γ + x 1 * Real.cos γ) * Real.sin (-γ) = x 0
      rw [Real.cos_neg, Real.sin_neg]; linear_combination (x 0) * Real.sin_sq_add_cos_sq γ
    · change (x 0 * Real.cos γ - x 1 * Real.sin γ) * Real.sin (-γ) +
        (x 0 * Real.sin γ + x 1 * Real.cos γ) * Real.cos (-γ) = x 1
      rw [Real.cos_neg, Real.sin_neg]; linear_combination (x 1) * Real.sin_sq_add_cos_sq γ
    · rfl
  right_inv x := by
    ext i; fin_cases i
    · change (x 0 * Real.cos (-γ) - x 1 * Real.sin (-γ)) * Real.cos γ -
        (x 0 * Real.sin (-γ) + x 1 * Real.cos (-γ)) * Real.sin γ = x 0
      rw [Real.cos_neg, Real.sin_neg]; linear_combination (x 0) * Real.sin_sq_add_cos_sq γ
    · change (x 0 * Real.cos (-γ) - x 1 * Real.sin (-γ)) * Real.sin γ +
        (x 0 * Real.sin (-γ) + x 1 * Real.cos (-γ)) * Real.cos γ = x 1
      rw [Real.cos_neg, Real.sin_neg]; linear_combination (x 1) * Real.sin_sq_add_cos_sq γ
    · rfl
  norm_map' x := by
    change ‖rotZFun γ x‖ = ‖x‖
    have hsq : ‖rotZFun γ x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_sq_space, norm_sq_space]
      have h0 : (rotZFun γ x) 0 = x 0 * Real.cos γ - x 1 * Real.sin γ := rfl
      have h1 : (rotZFun γ x) 1 = x 0 * Real.sin γ + x 1 * Real.cos γ := rfl
      have h2 : (rotZFun γ x) 2 = x 2 := rfl
      rw [h0, h1, h2]
      linear_combination ((x 0) ^ 2 + (x 1) ^ 2) * Real.sin_sq_add_cos_sq γ
    nlinarith [norm_nonneg (rotZFun γ x), norm_nonneg x]

private lemma rotZ_image_KBody (γ : ℝ) : rotZ γ '' KBody = KBody := by
  have hmem : ∀ (θ : ℝ) {x : Space}, x ∈ KBody → rotZ θ x ∈ KBody := by
    intro θ x hx v hv
    have hv' : ‖(rotZ θ).symm v‖ = 1 := by rw [(rotZ θ).symm.norm_map, hv]
    have h2 : ((rotZ θ).symm v) 2 = v 2 := rfl
    have hinner : inner ℝ (rotZ θ x) v = inner ℝ x ((rotZ θ).symm v) := by
      have := (rotZ θ).inner_map_map x ((rotZ θ).symm v)
      rwa [(rotZ θ).apply_symm_apply] at this
    rw [hinner, ← h2]
    exact hx ((rotZ θ).symm v) hv'
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hmem γ hx
  · intro hy
    refine ⟨(rotZ γ).symm y, ?_, (rotZ γ).apply_symm_apply y⟩
    exact hmem (-γ) hy

private def frameCanonFun (α : ℝ) (x : Space) : Space :=
  WithLp.toLp 2 ![x 0 * Real.cos α - x 2 * Real.sin α, x 1, x 0 * Real.sin α + x 2 * Real.cos α]

private def frameCanon (α : ℝ) : Space ≃ₗᵢ[ℝ] Space where
  toFun := frameCanonFun α
  invFun := frameCanonFun (-α)
  map_add' x y := by
    ext i; fin_cases i
    · change (x 0 + y 0) * Real.cos α - (x 2 + y 2) * Real.sin α =
        (x 0 * Real.cos α - x 2 * Real.sin α) + (y 0 * Real.cos α - y 2 * Real.sin α); ring
    · rfl
    · change (x 0 + y 0) * Real.sin α + (x 2 + y 2) * Real.cos α =
        (x 0 * Real.sin α + x 2 * Real.cos α) + (y 0 * Real.sin α + y 2 * Real.cos α); ring
  map_smul' c x := by
    ext i; fin_cases i
    · change (c * x 0) * Real.cos α - (c * x 2) * Real.sin α =
        c * (x 0 * Real.cos α - x 2 * Real.sin α); ring
    · rfl
    · change (c * x 0) * Real.sin α + (c * x 2) * Real.cos α =
        c * (x 0 * Real.sin α + x 2 * Real.cos α); ring
  left_inv x := by
    ext i; fin_cases i
    · change (x 0 * Real.cos α - x 2 * Real.sin α) * Real.cos (-α) -
        (x 0 * Real.sin α + x 2 * Real.cos α) * Real.sin (-α) = x 0
      rw [Real.cos_neg, Real.sin_neg]; linear_combination (x 0) * Real.sin_sq_add_cos_sq α
    · rfl
    · change (x 0 * Real.cos α - x 2 * Real.sin α) * Real.sin (-α) +
        (x 0 * Real.sin α + x 2 * Real.cos α) * Real.cos (-α) = x 2
      rw [Real.cos_neg, Real.sin_neg]; linear_combination (x 2) * Real.sin_sq_add_cos_sq α
  right_inv x := by
    ext i; fin_cases i
    · change (x 0 * Real.cos (-α) - x 2 * Real.sin (-α)) * Real.cos α -
        (x 0 * Real.sin (-α) + x 2 * Real.cos (-α)) * Real.sin α = x 0
      rw [Real.cos_neg, Real.sin_neg]; linear_combination (x 0) * Real.sin_sq_add_cos_sq α
    · rfl
    · change (x 0 * Real.cos (-α) - x 2 * Real.sin (-α)) * Real.sin α +
        (x 0 * Real.sin (-α) + x 2 * Real.cos (-α)) * Real.cos α = x 2
      rw [Real.cos_neg, Real.sin_neg]; linear_combination (x 2) * Real.sin_sq_add_cos_sq α
  norm_map' x := by
    change ‖frameCanonFun α x‖ = ‖x‖
    have hsq : ‖frameCanonFun α x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_sq_space, norm_sq_space]
      have h0 : (frameCanonFun α x) 0 = x 0 * Real.cos α - x 2 * Real.sin α := rfl
      have h1 : (frameCanonFun α x) 1 = x 1 := rfl
      have h2 : (frameCanonFun α x) 2 = x 0 * Real.sin α + x 2 * Real.cos α := rfl
      rw [h0, h1, h2]
      linear_combination ((x 0) ^ 2 + (x 2) ^ 2) * Real.sin_sq_add_cos_sq α
    nlinarith [norm_nonneg (frameCanonFun α x), norm_nonneg x]

private def liftPlane (w : Plane) : Space := WithLp.toLp 2 ![w 0, w 1, 0]

private lemma project_liftPlane (w : Plane) : project (liftPlane w) = w := by
  ext i; fin_cases i <;> rfl

private lemma liftPlane_project_add (x : Space) :
    liftPlane (project x) + (x 2) • e3Vec = x := by
  ext i; fin_cases i
  · change x 0 + x 2 * 0 = x 0; ring
  · change x 1 + x 2 * 0 = x 1; ring
  · change 0 + x 2 * 1 = x 2; ring

private lemma project_e3Vec : project e3Vec = 0 := by
  ext i; fin_cases i <;> rfl

private lemma norm_liftPlane (w : Plane) : ‖liftPlane w‖ = ‖w‖ := by
  have hsq : ‖liftPlane w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [norm_sq_space, norm_sq_plane]
    have h0 : (liftPlane w) 0 = w 0 := rfl
    have h1 : (liftPlane w) 1 = w 1 := rfl
    have h2 : (liftPlane w) 2 = 0 := rfl
    rw [h0, h1, h2]; ring
  nlinarith [norm_nonneg (liftPlane w), norm_nonneg w]

private lemma liftPlane_add (u w : Plane) : liftPlane (u + w) = liftPlane u + liftPlane w := by
  ext i; fin_cases i <;> simp [liftPlane]

private lemma liftPlane_smul (c : ℝ) (w : Plane) : liftPlane (c • w) = c • liftPlane w := by
  ext i; fin_cases i <;> simp [liftPlane]

private lemma planeIsometry_of_fix_e3 (M : Space ≃ₗᵢ[ℝ] Space) (hM : M e3Vec = e3Vec) :
    ∃ T : Plane ≃ₗᵢ[ℝ] Plane, ∀ x : Space, project (M x) = T (project x) := by
  have hMsymm : M.symm e3Vec = e3Vec := by
    have := congr_arg M.symm hM
    simpa using this.symm
  have hM_two : ∀ w : Plane, (M (liftPlane w)) 2 = 0 := by
    intro w
    have h1 : (M (liftPlane w)) 2 = inner ℝ (M (liftPlane w)) e3Vec := by
      rw [inner_space]; change (M (liftPlane w)) 2 = (M (liftPlane w)) 0 * 0 + (M (liftPlane w)) 1 * 0 + (M (liftPlane w)) 2 * 1; ring
    rw [h1, ← hM, M.inner_map_map, inner_space]
    change (liftPlane w) 0 * 0 + (liftPlane w) 1 * 0 + (liftPlane w) 2 * 1 = 0
    have hw2 : (liftPlane w) 2 = 0 := rfl
    rw [hw2]; ring
  have hMsymm_two : ∀ w : Plane, (M.symm (liftPlane w)) 2 = 0 := by
    intro w
    have h1 : (M.symm (liftPlane w)) 2 = inner ℝ (M.symm (liftPlane w)) e3Vec := by
      rw [inner_space]; change (M.symm (liftPlane w)) 2 = (M.symm (liftPlane w)) 0 * 0 + (M.symm (liftPlane w)) 1 * 0 + (M.symm (liftPlane w)) 2 * 1; ring
    rw [h1, ← hMsymm, M.symm.inner_map_map, inner_space]
    change (liftPlane w) 0 * 0 + (liftPlane w) 1 * 0 + (liftPlane w) 2 * 1 = 0
    have hw2 : (liftPlane w) 2 = 0 := rfl
    rw [hw2]; ring
  have hlift_M : ∀ w : Plane, liftPlane (project (M (liftPlane w))) = M (liftPlane w) := by
    intro w
    have := liftPlane_project_add (M (liftPlane w))
    rw [hM_two w, zero_smul, add_zero] at this
    exact this
  have hlift_Msymm : ∀ w : Plane, liftPlane (project (M.symm (liftPlane w))) = M.symm (liftPlane w) := by
    intro w
    have := liftPlane_project_add (M.symm (liftPlane w))
    rw [hMsymm_two w, zero_smul, add_zero] at this
    exact this
  let T : Plane ≃ₗᵢ[ℝ] Plane :=
    { toFun := fun w => project (M (liftPlane w))
      invFun := fun w => project (M.symm (liftPlane w))
      map_add' := fun u w => by rw [liftPlane_add, map_add, project_add]
      map_smul' := fun c w => by rw [liftPlane_smul, map_smul, project_smul]; rfl
      left_inv := fun w => by dsimp only; rw [hlift_M, M.symm_apply_apply, project_liftPlane]
      right_inv := fun w => by dsimp only; rw [hlift_Msymm, M.apply_symm_apply, project_liftPlane]
      norm_map' := fun w => by
        change ‖project (M (liftPlane w))‖ = ‖w‖
        rw [← norm_liftPlane, hlift_M, M.norm_map, norm_liftPlane] }
  refine ⟨T, fun x => ?_⟩
  have hx := liftPlane_project_add x
  conv_lhs => rw [← hx]
  rw [map_add, map_smul, hM, project_add, project_smul, project_e3Vec, smul_zero, add_zero]
  rfl

private lemma volume_project_frame_KBody_eq_canon (frame : Space ≃ₗᵢ[ℝ] Space) :
    ∃ α : ℝ, volume ((project ∘ frame) '' KBody) =
      volume ((project ∘ frameCanon α) '' KBody) := by
  have hu : ‖frame.symm e3Vec‖ = 1 := by rw [frame.symm.norm_map, norm_e3Vec]
  obtain ⟨α, _, γ, _, hfg⟩ := exists_vVec_of_norm_eq_one hu
  let M : Space ≃ₗᵢ[ℝ] Space := (frameCanon α).symm.trans ((rotZ γ).trans frame)
  have hM : M e3Vec = e3Vec := by
    change frame (rotZ γ ((frameCanon α).symm e3Vec)) = e3Vec
    have hstep : rotZ γ ((frameCanon α).symm e3Vec) = vVec α γ := by
      ext i; fin_cases i
      · change (0 * Real.cos (-α) - 1 * Real.sin (-α)) * Real.cos γ - 0 * Real.sin γ =
          Real.sin α * Real.cos γ
        rw [Real.sin_neg]; ring
      · change (0 * Real.cos (-α) - 1 * Real.sin (-α)) * Real.sin γ + 0 * Real.cos γ =
          Real.sin α * Real.sin γ
        rw [Real.sin_neg]; ring
      · change 0 * Real.sin (-α) + 1 * Real.cos (-α) = Real.cos α
        rw [Real.cos_neg]; ring
    rw [hstep, ← hfg, frame.apply_symm_apply]
  obtain ⟨T, hT⟩ := planeIsometry_of_fix_e3 M hM
  refine ⟨α, ?_⟩
  have himg : (project ∘ frame) '' KBody = T '' ((project ∘ frameCanon α) '' KBody) := by
    have hcomp : ∀ x : Space, project (frame (rotZ γ x)) = T (project (frameCanon α x)) := by
      intro x
      have h1 : frame (rotZ γ x) = M (frameCanon α x) := by
        change frame (rotZ γ x) = frame (rotZ γ ((frameCanon α).symm (frameCanon α x)))
        rw [(frameCanon α).symm_apply_apply]
      rw [h1, hT]
    calc
      (project ∘ frame) '' KBody = (project ∘ frame) '' (rotZ γ '' KBody) := by
        rw [rotZ_image_KBody]
      _ = (fun x => project (frame (rotZ γ x))) '' KBody := by
        rw [← Set.image_comp]; rfl
      _ = (fun x => T (project (frameCanon α x))) '' KBody := by
        congr 1; funext x; exact hcomp x
      _ = T '' ((project ∘ frameCanon α) '' KBody) := by
        rw [← Set.image_comp]; rfl
  rw [himg]
  have hpre : T '' ((project ∘ frameCanon α) '' KBody) =
      T.symm ⁻¹' ((project ∘ frameCanon α) '' KBody) := by
    ext w
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨y, hy, rfl⟩; simpa using hy
    · intro hw; exact ⟨T.symm w, hw, T.apply_symm_apply w⟩
  rw [hpre]
  exact T.symm.measurePreserving.measure_preimage_equiv
    (f := T.symm.toHomeomorph.toMeasurableEquiv) _

/-! ##### 5.2 Parametrization, Interior Coverage, Injectivity, and Jacobian -/

private def projα (α : ℝ) (x : Space) : Plane := project (frameCanon α x)
private def Pα (α : ℝ) : Set Plane := projα α '' KBody
private def uα (α : ℝ) : Space := WithLp.toLp 2 ![Real.sin α, 0, Real.cos α]
private def e1α (α : ℝ) : Space := WithLp.toLp 2 ![Real.cos α, 0, -Real.sin α]
private def e2α : Space := WithLp.toLp 2 ![0, 1, 0]

private def Dα (α φ θ : ℝ) : ℝ :=
  Real.sin α * Real.sin φ * Real.cos θ + Real.cos α * Real.cos φ

private def Φα (α : ℝ) (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![R (p 0) * Real.cos (p 1) * Real.cos α - Z (p 0) * Real.sin α, R (p 0) * Real.sin (p 1)]

private def Uα (α : ℝ) : Set (Fin 2 → ℝ) :=
  { p | p 0 ∈ Ioo (0 : ℝ) Real.pi ∧ p 1 ∈ Ioo (-Real.pi) Real.pi ∧ 0 < Dα α (p 0) (p 1) }

private def Seam : Set (Fin 2 → ℝ) :=
  { p | p 0 = 0 ∨ p 0 = Real.pi ∨ p 1 = -Real.pi ∨ p 1 = Real.pi }

private lemma norm_uα (α : ℝ) : ‖uα α‖ = 1 := by
  have hsq : ‖uα α‖ ^ 2 = 1 := by
    rw [norm_sq_space]
    have h0 : (uα α) 0 = Real.sin α := rfl
    have h1 : (uα α) 1 = 0 := rfl
    have h2 : (uα α) 2 = Real.cos α := rfl
    rw [h0, h1, h2]
    have := Real.sin_sq_add_cos_sq α
    nlinarith
  nlinarith [norm_nonneg (uα α)]

private lemma frameCanon_two (α : ℝ) (x : Space) :
    (frameCanon α x) 2 = inner ℝ x (uα α) := by
  rw [inner_space]
  change x 0 * Real.sin α + x 2 * Real.cos α = x 0 * Real.sin α + x 1 * 0 + x 2 * Real.cos α
  ring

private lemma inner_uα_vVec (α φ θ : ℝ) :
    inner ℝ (uα α) (vVec φ θ) = Dα α φ θ := by
  rw [inner_space]
  change Real.sin α * (Real.sin φ * Real.cos θ) + 0 * (Real.sin φ * Real.sin θ) +
    Real.cos α * Real.cos φ = Dα α φ θ
  unfold Dα; ring

private lemma decomp_frameCanon (α : ℝ) (x : Space) :
    x = (projα α x 0) • e1α α + (projα α x 1) • e2α + (inner ℝ x (uα α)) • uα α := by
  ext i; fin_cases i
  · rw [← frameCanon_two]
    change x 0 = (x 0 * Real.cos α - x 2 * Real.sin α) * Real.cos α + x 1 * 0 +
      (x 0 * Real.sin α + x 2 * Real.cos α) * Real.sin α
    linear_combination -(x 0) * Real.sin_sq_add_cos_sq α
  · rw [← frameCanon_two]
    change x 1 = (x 0 * Real.cos α - x 2 * Real.sin α) * 0 + x 1 * 1 +
      (x 0 * Real.sin α + x 2 * Real.cos α) * 0
    ring
  · rw [← frameCanon_two]
    change x 2 = (x 0 * Real.cos α - x 2 * Real.sin α) * (-Real.sin α) + x 1 * 0 +
      (x 0 * Real.sin α + x 2 * Real.cos α) * Real.cos α
    linear_combination -(x 2) * Real.sin_sq_add_cos_sq α

private lemma projα_combo (α : ℝ) (w : Plane) (s : ℝ) :
    projα α (w 0 • e1α α + w 1 • e2α + s • uα α) = w := by
  ext i; fin_cases i
  · change (w 0 * Real.cos α + w 1 * 0 + s * Real.sin α) * Real.cos α -
      (w 0 * (-Real.sin α) + w 1 * 0 + s * Real.cos α) * Real.sin α = w 0
    linear_combination (w 0) * Real.sin_sq_add_cos_sq α
  · change w 0 * 0 + w 1 * 1 + s * 0 = w 1; ring

private lemma inner_combo_uα (α : ℝ) (w : Plane) (s : ℝ) :
    inner ℝ (w 0 • e1α α + w 1 • e2α + s • uα α) (uα α) = s := by
  rw [← frameCanon_two]
  change (w 0 * Real.cos α + w 1 * 0 + s * Real.sin α) * Real.sin α +
    (w 0 * (-Real.sin α) + w 1 * 0 + s * Real.cos α) * Real.cos α = s
  linear_combination s * Real.sin_sq_add_cos_sq α

private lemma inner_eq_projα_add_uα (α : ℝ) (x y : Space) :
    inner ℝ x y = inner ℝ (projα α x) (projα α y) + inner ℝ x (uα α) * inner ℝ y (uα α) := by
  rw [← (frameCanon α).inner_map_map x y, inner_space, inner_plane, frameCanon_two, frameCanon_two]
  rfl

private lemma Φα_apply_vec (α φ θ : ℝ) :
    Φα α ![φ, θ] = WithLp.ofLp (projα α (XVec φ θ)) := by
  ext i; fin_cases i <;> rfl

private lemma Φα_image_Uα_subset (α : ℝ) :
    Φα α '' Uα α ⊆ WithLp.ofLp '' Pα α := by
  rintro _ ⟨p, hp, rfl⟩
  have hp_eq : p = ![p 0, p 1] := by ext i; fin_cases i <;> rfl
  rw [hp_eq, Φα_apply_vec]
  exact ⟨projα α (XVec (p 0) (p 1)), ⟨XVec (p 0) (p 1), XVec_mem_KBody (Ioo_subset_Icc_self hp.1) (p 1), rfl⟩, rfl⟩

private lemma interior_Pα_subset (α : ℝ) :
    WithLp.ofLp '' interior (Pα α) ⊆ Φα α '' Uα α ∪ Φα α '' Seam := by
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior w hw
  have hballP : Metric.ball w δ ⊆ Pα α := hball.trans interior_subset
  let lift : ℝ → Space := fun s => w 0 • e1α α + w 1 • e2α + s • uα α
  let Sw : Set ℝ := { s : ℝ | lift s ∈ KBody }
  have hwP : w ∈ Pα α := interior_subset hw
  obtain ⟨x0, hx0K, hx0p⟩ := hwP
  have hSw_ne : Sw.Nonempty := by
    refine ⟨inner ℝ x0 (uα α), ?_⟩
    change lift (inner ℝ x0 (uα α)) ∈ KBody
    have heq : lift (inner ℝ x0 (uα α)) = x0 := by
      dsimp [lift]; rw [← hx0p]; exact (decomp_frameCanon α x0).symm
    rwa [heq]
  have hSw_bdd : BddAbove Sw := by
    refine ⟨3, fun s hs => ?_⟩
    have hmem : lift s ∈ Metric.closedBall (0 : Space) 3 := KBody_subset_closedBall hs
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have hcs : inner ℝ (lift s) (uα α) ≤ ‖lift s‖ := by
      have := (abs_le.mp (abs_real_inner_le_norm (lift s) (uα α))).2
      rwa [norm_uα α, mul_one] at this
    rw [inner_combo_uα] at hcs
    linarith
  have hSw_closed : IsClosed Sw :=
    isClosed_KBody.preimage (by dsimp [lift]; fun_prop)
  let sStar : ℝ := sSup Sw
  have hsStar_mem : sStar ∈ Sw := hSw_closed.csSup_mem hSw_ne hSw_bdd
  let xStar : Space := lift sStar
  have hxStar_K : xStar ∈ KBody := hsStar_mem
  have hxStar_proj : projα α xStar = w := projα_combo α w sStar
  have hno_step : ∀ t : ℝ, 0 < t → xStar + t • uα α ∉ KBody := by
    intro t ht hmem
    have hstep : xStar + t • uα α = lift (sStar + t) := by
      dsimp [xStar, lift]; rw [add_smul, add_assoc]
    rw [hstep] at hmem
    have hle : sStar + t ≤ sStar := le_csSup hSw_bdd hmem
    linarith
  -- Step B1: xStar attains the support function in some unit direction v
  let ψ : Space → ℝ := fun v => h0 (v 2) - inner ℝ xStar v
  have hψ_cont : ContinuousOn ψ (Metric.sphere (0 : Space) 1) := by
    have hproj2 : Continuous (fun v : Space => v 2) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)
    have hmaps : MapsTo (fun v : Space => v 2) (Metric.sphere (0 : Space) 1) (Icc (-1 : ℝ) 1) := by
      intro v hv
      rw [Metric.mem_sphere, dist_zero_right] at hv
      have hsq := norm_sq_space v
      rw [hv, one_pow] at hsq
      constructor <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    exact (h0_continuousOn_Icc1.comp hproj2.continuousOn hmaps).sub
      (continuous_const.inner continuous_id).continuousOn
  have hex_v : ∃ v : Space, ‖v‖ = 1 ∧ inner ℝ xStar v = h0 (v 2) := by
    by_contra hnone
    push Not at hnone
    have hψ_pos : ∀ v ∈ Metric.sphere (0 : Space) 1, 0 < ψ v := by
      intro v hv
      rw [Metric.mem_sphere, dist_zero_right] at hv
      have hle := hxStar_K v hv
      have hne := hnone v hv
      dsimp [ψ]
      exact sub_pos.mpr (lt_of_le_of_ne hle hne)
    have hsphere_ne : (Metric.sphere (0 : Space) 1).Nonempty :=
      ⟨e3Vec, by rw [Metric.mem_sphere, dist_zero_right]; exact norm_e3Vec⟩
    obtain ⟨v0, hv0_mem, hv0_min⟩ := (isCompact_sphere (0 : Space) 1).exists_isMinOn hsphere_ne hψ_cont
    have hm_pos : 0 < ψ v0 := hψ_pos v0 hv0_mem
    have hstep_mem : xStar + (ψ v0 / 2) • uα α ∈ KBody := by
      intro v hv
      have hvs : v ∈ Metric.sphere (0 : Space) 1 := by rwa [Metric.mem_sphere, dist_zero_right]
      have hmin_le : ψ v0 ≤ ψ v := hv0_min hvs
      have hcs : inner ℝ (uα α) v ≤ 1 := by
        have := (abs_le.mp (abs_real_inner_le_norm (uα α) v)).2
        rwa [norm_uα α, hv, mul_one] at this
      rw [inner_add_left, inner_smul_left, conj_trivial]
      dsimp [ψ] at hmin_le
      nlinarith
    exact hno_step (ψ v0 / 2) (by linarith) hstep_mem
  obtain ⟨v, hv_norm, hv_eq⟩ := hex_v
  -- Step B2: Identify xStar = XVec φ θ by first-variation uniqueness
  obtain ⟨φ, hφ, θ, hθ, rfl⟩ := exists_vVec_of_norm_eq_one hv_norm
  have hxStar_eq : xStar = XVec φ θ :=
    eq_XVec_of_mem_KBody_of_inner_eq hxStar_K hφ hv_eq
  -- Step B3: Prove 0 < inner ℝ (uα α) (vVec φ θ) = Dα α φ θ
  have hD_pos : 0 < Dα α φ θ := by
    rw [← inner_uα_vVec]
    by_contra hle
    push Not at hle
    rcases lt_or_eq_of_le hle with hlt | heq0
    · -- Case inner ℝ (uα α) (vVec φ θ) < 0: compactness gives small positive step inside KBody
      let C : Set Space := Metric.sphere (0 : Space) 1 ∩ { v' : Space | 0 ≤ inner ℝ (uα α) v' }
      have hC_compact : IsCompact C :=
        (isCompact_sphere (0 : Space) 1).inter_right
          (isClosed_le continuous_const (continuous_const.inner continuous_id))
      have hC_pos : ∀ v' ∈ C, 0 < ψ v' := by
        intro v' hv'
        have hv'_norm : ‖v'‖ = 1 := by
          have hs := hv'.1
          rwa [Metric.mem_sphere, dist_zero_right] at hs
        have hv'_ne : vVec φ θ ≠ v' := by
          intro heq
          have : 0 ≤ inner ℝ (uα α) (vVec φ θ) := heq ▸ hv'.2
          linarith
        obtain ⟨φ', hφ', θ', _, rfl⟩ := exists_vVec_of_norm_eq_one hv'_norm
        dsimp [ψ]
        rw [hxStar_eq]
        have h2 : (vVec φ' θ') 2 = Real.cos φ' := rfl
        rw [h2]
        exact sub_pos.mpr (inner_XVec_vVec_lt hφ hφ' hv'_ne)
      rcases C.eq_empty_or_nonempty with hC_emp | hC_ne
      · have hstep_mem : xStar + (1 : ℝ) • uα α ∈ KBody := by
          intro v' hv'
          have hneg : inner ℝ (uα α) v' < 0 := by
            by_contra hge
            push Not at hge
            have hmemC : v' ∈ C := ⟨by rwa [Metric.mem_sphere, dist_zero_right], hge⟩
            rw [hC_emp] at hmemC
            exact hmemC
          rw [inner_add_left, inner_smul_left, conj_trivial]
          linarith [hxStar_K v' hv']
        exact hno_step 1 (by norm_num) hstep_mem
      · obtain ⟨v0, hv0_mem, hv0_min⟩ :=
          hC_compact.exists_isMinOn hC_ne (hψ_cont.mono inter_subset_left)
        have hm_pos : 0 < ψ v0 := hC_pos v0 hv0_mem
        have hstep_mem : xStar + (ψ v0 / 2) • uα α ∈ KBody := by
          intro v' hv'
          rw [inner_add_left, inner_smul_left, conj_trivial]
          rcases lt_or_ge (inner ℝ (uα α) v') 0 with hneg | hge
          · nlinarith [hxStar_K v' hv']
          · have hmemC : v' ∈ C := ⟨by rwa [Metric.mem_sphere, dist_zero_right], hge⟩
            have hmin_le : ψ v0 ≤ ψ v' := hv0_min hmemC
            have hcs : inner ℝ (uα α) v' ≤ 1 := by
              have := (abs_le.mp (abs_real_inner_le_norm (uα α) v')).2
              rwa [norm_uα α, hv', mul_one] at this
            dsimp [ψ] at hmin_le
            nlinarith
        exact hno_step (ψ v0 / 2) (by linarith) hstep_mem
    · -- Case inner ℝ (uα α) (vVec φ θ) = 0: perturb w in direction projα α (vVec φ θ)
      have heq0' : inner ℝ (vVec φ θ) (uα α) = 0 := by
        rw [real_inner_comm]; exact heq0
      have hv_proj_norm : ‖projα α (vVec φ θ)‖ = 1 := by
        have h1 := inner_eq_projα_add_uα α (vVec φ θ) (vVec φ θ)
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_vVec, one_pow,
          heq0'] at h1
        nlinarith [norm_nonneg (projα α (vVec φ θ))]
      let w' : Plane := w + (δ / 2) • projα α (vVec φ θ)
      have hw'_ball : w' ∈ Metric.ball w δ := by
        rw [Metric.mem_ball, dist_eq_norm]
        dsimp [w']
        rw [add_sub_cancel_left, norm_smul, hv_proj_norm, mul_one,
          Real.norm_of_nonneg (by linarith)]
        linarith
      obtain ⟨x', hx'K, hx'p⟩ := hballP hw'_ball
      have hinner_x' : inner ℝ x' (vVec φ θ) = h0 ((vVec φ θ) 2) + δ / 2 := by
        rw [inner_eq_projα_add_uα α x' (vVec φ θ), heq0', mul_zero, add_zero, hx'p]
        dsimp [w']
        rw [inner_add_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq,
          hv_proj_norm, one_pow, mul_one]
        have hxStar_in : inner ℝ w (projα α (vVec φ θ)) = h0 ((vVec φ θ) 2) := by
          have h1 := inner_eq_projα_add_uα α xStar (vVec φ θ)
          rw [hxStar_proj, heq0', mul_zero, add_zero] at h1
          linarith [hv_eq]
        linarith
      have hle_x' := hx'K (vVec φ θ) (norm_vVec φ θ)
      linarith
  -- Step B4: Either ![φ, θ] ∈ Seam or ![φ, θ] ∈ Uα α
  have hw_eq : WithLp.ofLp w = Φα α ![φ, θ] := by
    rw [← hxStar_proj, hxStar_eq, Φα_apply_vec]
  rw [hw_eq]
  by_cases hseam : φ = 0 ∨ φ = Real.pi ∨ θ = -Real.pi ∨ θ = Real.pi
  · right
    exact ⟨![φ, θ], hseam, rfl⟩
  · left
    push Not at hseam
    refine ⟨![φ, θ], ?_, rfl⟩
    exact ⟨⟨lt_of_le_of_ne hφ.1 (Ne.symm hseam.1), lt_of_le_of_ne hφ.2 hseam.2.1⟩,
      ⟨lt_of_le_of_ne hθ.1 (Ne.symm hseam.2.2.1), lt_of_le_of_ne hθ.2 hseam.2.2.2⟩, hD_pos⟩

private lemma injOn_Φα (α : ℝ) : Set.InjOn (Φα α) (Uα α) := by
  have hstep : ∀ {p₁ p₂ : Fin 2 → ℝ}, p₁ ∈ Uα α → p₂ ∈ Uα α → Φα α p₁ = Φα α p₂ →
      0 ≤ inner ℝ (XVec (p₁ 0) (p₁ 1) - XVec (p₂ 0) (p₂ 1)) (uα α) → p₁ = p₂ := by
    intro p₁ p₂ hp₁ hp₂ heq hs
    have hp₁_eq : p₁ = ![p₁ 0, p₁ 1] := by ext i; fin_cases i <;> rfl
    have hp₂_eq : p₂ = ![p₂ 0, p₂ 1] := by ext i; fin_cases i <;> rfl
    have hproj_eq : projα α (XVec (p₁ 0) (p₁ 1)) = projα α (XVec (p₂ 0) (p₂ 1)) := by
      apply WithLp.ofLp_injective
      rw [← Φα_apply_vec, ← Φα_apply_vec, ← hp₁_eq, ← hp₂_eq, heq]
    let x₁ := XVec (p₁ 0) (p₁ 1)
    let x₂ := XVec (p₂ 0) (p₂ 1)
    let v₁ := vVec (p₁ 0) (p₁ 1)
    let v₂ := vVec (p₂ 0) (p₂ 1)
    let s := inner ℝ (x₁ - x₂) (uα α)
    have hdiff : x₁ - x₂ = s • uα α := by
      have h1 := decomp_frameCanon α x₁
      have h2 := decomp_frameCanon α x₂
      have h3 : inner ℝ (x₁ - x₂) (uα α) = inner ℝ x₁ (uα α) - inner ℝ x₂ (uα α) :=
        inner_sub_left _ _ _
      dsimp [s]
      rw [h3]
      calc
        x₁ - x₂ = ((projα α x₁ 0) • e1α α + (projα α x₁ 1) • e2α + (inner ℝ x₁ (uα α)) • uα α) -
            ((projα α x₂ 0) • e1α α + (projα α x₂ 1) • e2α + (inner ℝ x₂ (uα α)) • uα α) := by
          conv_lhs => rw [h1, h2]
        _ = (inner ℝ x₁ (uα α) - inner ℝ x₂ (uα α)) • uα α := by
          rw [hproj_eq, sub_smul]; abel
    have hdot : inner ℝ x₁ v₂ - inner ℝ x₂ v₂ = s * inner ℝ (uα α) v₂ := by
      rw [← inner_sub_left, hdiff, inner_smul_left, conj_trivial]
    have hle1 : inner ℝ x₁ v₂ ≤ h0 (Real.cos (p₂ 0)) := by
      have := XVec_mem_KBody (Ioo_subset_Icc_self hp₁.1) (p₁ 1) v₂ (norm_vVec _ _)
      exact this
    have heq2 : inner ℝ x₂ v₂ = h0 (Real.cos (p₂ 0)) := inner_XVec_vVec_self (p₂ 0) (p₂ 1)
    have hpos_uv2 : 0 < inner ℝ (uα α) v₂ := by rw [inner_uα_vVec]; exact hp₂.2.2
    have heq1 : inner ℝ x₁ v₂ = h0 (Real.cos (p₂ 0)) := by nlinarith
    have hv_eq : v₁ = v₂ := by
      by_contra hne
      have hlt := inner_XVec_vVec_lt (Ioo_subset_Icc_self hp₁.1) (Ioo_subset_Icc_self hp₂.1) hne
      linarith
    obtain ⟨h0eq, h1eq⟩ := vVec_injOn hp₁.1 hp₂.1 hp₁.2.1 hp₂.2.1 hv_eq
    ext i; fin_cases i
    · exact h0eq
    · exact h1eq
  intro p₁ hp₁ p₂ hp₂ heq
  rcases le_total 0 (inner ℝ (XVec (p₁ 0) (p₁ 1) - XVec (p₂ 0) (p₂ 1)) (uα α)) with hs | hs
  · exact hstep hp₁ hp₂ heq hs
  · have hs' : 0 ≤ inner ℝ (XVec (p₂ 0) (p₂ 1) - XVec (p₁ 0) (p₁ 1)) (uα α) := by
      rw [← neg_sub, inner_neg_left]; linarith
    exact (hstep hp₂ hp₁ heq.symm hs').symm

private def JΦ (α : ℝ) (p : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![rho (Real.cos (p 0)) * (Real.cos (p 0) * Real.cos (p 1) * Real.cos α + Real.sin (p 0) * Real.sin α),
      -R (p 0) * Real.sin (p 1) * Real.cos α],
    ![rho (Real.cos (p 0)) * Real.cos (p 0) * Real.sin (p 1),
      R (p 0) * Real.cos (p 1)]]

private lemma hasFDerivAt_Φα (α : ℝ) (p : Fin 2 → ℝ) :
    HasFDerivAt (Φα α) (Matrix.toLin' (JΦ α p)).toContinuousLinearMap p := by
  apply hasFDerivAt_pi''
  intro i
  fin_cases i
  · have hR := hasFDerivAt_comp_proj (0 : Fin 2) p (hasDerivAt_R (p 0))
    have hcos := hasFDerivAt_comp_proj (1 : Fin 2) p (Real.hasDerivAt_cos (p 1))
    have hZ := hasFDerivAt_comp_proj (0 : Fin 2) p (hasDerivAt_Z (p 0))
    have h0 := ((hR.mul hcos).mul_const (Real.cos α)).sub (hZ.mul_const (Real.sin α))
    refine hasFDerivAt_of_eq h0 ?_
    ext v
    change _ = (Matrix.toLin' (JΦ α p) v) 0
    rw [Matrix.toLin'_apply]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, JΦ]
    ring
  · have hR := hasFDerivAt_comp_proj (0 : Fin 2) p (hasDerivAt_R (p 0))
    have hsin := hasFDerivAt_comp_proj (1 : Fin 2) p (Real.hasDerivAt_sin (p 1))
    have h1 := hR.mul hsin
    refine hasFDerivAt_of_eq h1 ?_
    ext v
    change _ = (Matrix.toLin' (JΦ α p) v) 1
    rw [Matrix.toLin'_apply]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, JΦ]
    ring

private lemma det_JΦ (α : ℝ) (p : Fin 2 → ℝ) :
    ((Matrix.toLin' (JΦ α p)).toContinuousLinearMap).det =
      fPoly (Real.cos (p 0)) * Real.sin (p 0) * Dα α (p 0) (p 1) := by
  change LinearMap.det (Matrix.toLin' (JΦ α p)) = _
  rw [LinearMap.det_toLin', Matrix.det_fin_two]
  simp only [JΦ, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hcs := Real.sin_sq_add_cos_sq (p 1)
  have hqpos : 0 < qPoly (Real.cos (p 0)) := by
    linarith [(qPoly_bounds (cos_mem_Icc1 (p 0))).1]
  have hsq_ne : Real.sqrt (qPoly (Real.cos (p 0))) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hqpos)
  have hrhoR : rho (Real.cos (p 0)) * R (p 0) = fPoly (Real.cos (p 0)) * Real.sin (p 0) := by
    unfold rho R
    field_simp [hsq_ne]
  have hfactor :
      rho (Real.cos (p 0)) * (Real.cos (p 0) * Real.cos (p 1) * Real.cos α + Real.sin (p 0) * Real.sin α) *
        (R (p 0) * Real.cos (p 1)) -
      (-R (p 0) * Real.sin (p 1) * Real.cos α) * (rho (Real.cos (p 0)) * Real.cos (p 0) * Real.sin (p 1)) =
      (rho (Real.cos (p 0)) * R (p 0)) *
        (Real.cos (p 0) * Real.cos α * (Real.sin (p 1) ^ 2 + Real.cos (p 1) ^ 2) +
          Real.sin (p 0) * Real.sin α * Real.cos (p 1)) := by
    ring
  rw [hfactor, hrhoR, hcs]
  unfold Dα
  ring

private lemma volume_Seam : volume Seam = 0 := by
  have hsub : Seam =
      { p : Fin 2 → ℝ | p 0 = 0 } ∪ { p : Fin 2 → ℝ | p 0 = Real.pi } ∪
      { p : Fin 2 → ℝ | p 1 = -Real.pi } ∪ { p : Fin 2 → ℝ | p 1 = Real.pi } := by
    ext p
    simp [Seam, or_assoc]
  rw [hsub]
  refine le_antisymm ?_ bot_le
  calc
    volume ({ p : Fin 2 → ℝ | p 0 = 0 } ∪ { p : Fin 2 → ℝ | p 0 = Real.pi } ∪
        { p : Fin 2 → ℝ | p 1 = -Real.pi } ∪ { p : Fin 2 → ℝ | p 1 = Real.pi })
        ≤ volume ({ p : Fin 2 → ℝ | p 0 = 0 } ∪ { p : Fin 2 → ℝ | p 0 = Real.pi } ∪
            { p : Fin 2 → ℝ | p 1 = -Real.pi }) + volume { p : Fin 2 → ℝ | p 1 = Real.pi } :=
          measure_union_le _ _
    _ ≤ volume ({ p : Fin 2 → ℝ | p 0 = 0 } ∪ { p : Fin 2 → ℝ | p 0 = Real.pi }) +
          volume { p : Fin 2 → ℝ | p 1 = -Real.pi } + volume { p : Fin 2 → ℝ | p 1 = Real.pi } := by
          gcongr; exact measure_union_le _ _
    _ ≤ volume { p : Fin 2 → ℝ | p 0 = 0 } + volume { p : Fin 2 → ℝ | p 0 = Real.pi } +
          volume { p : Fin 2 → ℝ | p 1 = -Real.pi } + volume { p : Fin 2 → ℝ | p 1 = Real.pi } := by
          gcongr; exact measure_union_le _ _
    _ = 0 := by
          rw [volume_coord_eq_zero 0 0, volume_coord_eq_zero 0 Real.pi,
            volume_coord_eq_zero 1 (-Real.pi), volume_coord_eq_zero 1 Real.pi]
          simp

private lemma volume_Pα_eq_volume_Φα (α : ℝ) :
    volume (Pα α) = volume (Φα α '' Uα α) := by
  have hofLp_eq : ∀ s : Set Plane, volume (WithLp.ofLp '' s) = volume s := by
    intro s
    have hpre : WithLp.ofLp '' s = (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) ⁻¹' s := by
      ext p
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro hp; exact ⟨WithLp.toLp 2 p, hp, rfl⟩
    rw [hpre]
    exact (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage_equiv
      (f := MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) s
  rw [← hofLp_eq (Pα α)]
  apply le_antisymm
  · have hP_closed : IsClosed (Pα α) := by
      have hcont : Continuous (projα α) := by
        have hproj_cont : Continuous project := by
          refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
          exact PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i.castSucc
        exact hproj_cont.comp (frameCanon α).continuous
      exact (isCompact_KBody.image hcont).isClosed
    have hP_conv : Convex ℝ (Pα α) := by
      let L : Space →ₗ[ℝ] Plane :=
        { toFun := projα α
          map_add' := fun x y => by unfold projα; rw [map_add, project_add]
          map_smul' := fun c x => by unfold projα; rw [map_smul, project_smul]; rfl }
      exact convex_KBody.linear_image L
    have hfront : volume (frontier (Pα α)) = 0 := hP_conv.addHaar_frontier volume
    have hdiff_Φ : Differentiable ℝ (Φα α) := fun p => (hasFDerivAt_Φα α p).differentiableAt
    have hseam0 : volume (Φα α '' Seam) = 0 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        hdiff_Φ.differentiableOn volume_Seam
    have hP_sub : Pα α ⊆ interior (Pα α) ∪ frontier (Pα α) := by
      intro w hw
      by_cases hi : w ∈ interior (Pα α)
      · exact Or.inl hi
      · exact Or.inr ⟨subset_closure hw, hi⟩
    have hsub : WithLp.ofLp '' Pα α ⊆
        (Φα α '' Uα α ∪ Φα α '' Seam) ∪ WithLp.ofLp '' frontier (Pα α) := by
      calc
        WithLp.ofLp '' Pα α ⊆ WithLp.ofLp '' (interior (Pα α) ∪ frontier (Pα α)) :=
          image_mono hP_sub
        _ = WithLp.ofLp '' interior (Pα α) ∪ WithLp.ofLp '' frontier (Pα α) := image_union _ _ _
        _ ⊆ (Φα α '' Uα α ∪ Φα α '' Seam) ∪ WithLp.ofLp '' frontier (Pα α) :=
          union_subset_union_left _ (interior_Pα_subset α)
    calc
      volume (WithLp.ofLp '' Pα α)
          ≤ volume ((Φα α '' Uα α ∪ Φα α '' Seam) ∪ WithLp.ofLp '' frontier (Pα α)) :=
            measure_mono hsub
      _ ≤ volume (Φα α '' Uα α ∪ Φα α '' Seam) + volume (WithLp.ofLp '' frontier (Pα α)) :=
            measure_union_le _ _
      _ ≤ volume (Φα α '' Uα α) + volume (Φα α '' Seam) + volume (WithLp.ofLp '' frontier (Pα α)) := by
            gcongr; exact measure_union_le _ _
      _ = volume (Φα α '' Uα α) := by rw [hseam0, hofLp_eq, hfront, add_zero, add_zero]
  · exact measure_mono (Φα_image_Uα_subset α)

/-! ##### 5.3 Evaluation of the 2D Surface Integral via Antipodal Pairing and 3D Ball Symmetry -/

private def QBox : Set (ℝ × ℝ) := Ioo (0 : ℝ) Real.pi ×ˢ Ioo (-Real.pi) Real.pi
private def QPos : Set (ℝ × ℝ) := Ioo (0 : ℝ) Real.pi ×ˢ Ioo (0 : ℝ) Real.pi
private def QNeg : Set (ℝ × ℝ) := Ioo (0 : ℝ) Real.pi ×ˢ Ioo (-Real.pi) 0

private lemma QBox_ae_eq : (QBox : Set (ℝ × ℝ)) =ᵐ[volume] (QPos ∪ QNeg : Set (ℝ × ℝ)) := by
  have hsub : QPos ∪ QNeg ⊆ QBox := by
    rintro ⟨φ, θ⟩ (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1, ⟨by linarith [h2.1, Real.pi_pos], h2.2⟩⟩
    · exact ⟨h1, ⟨h2.1, by linarith [h2.2, Real.pi_pos]⟩⟩
  have hdiff : QBox \ (QPos ∪ QNeg) ⊆ Ioo (0 : ℝ) Real.pi ×ˢ ({0} : Set ℝ) := by
    rintro ⟨φ, θ⟩ ⟨⟨h1, h2⟩, hnot⟩
    refine ⟨h1, ?_⟩
    simp only [mem_singleton_iff]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hnot (Or.inr ⟨h1, ⟨h2.1, hlt⟩⟩)
    · exact hnot (Or.inl ⟨h1, ⟨hgt, h2.2⟩⟩)
  have hzero : volume (Ioo (0 : ℝ) Real.pi ×ˢ ({0} : Set ℝ)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  have hemp : (QPos ∪ QNeg) \ QBox = ∅ :=
    eq_empty_of_forall_notMem (fun x hx => hx.2 (hsub hx.1))
  exact Filter.EventuallyEq.symm (ae_eq_set.mpr
    ⟨by rw [hemp, measure_empty], measure_mono_null hdiff hzero⟩)

private def tauEquiv : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toFun q := (Real.pi - q.1, q.2 - Real.pi)
  invFun q := (Real.pi - q.1, q.2 + Real.pi)
  left_inv q := by ext <;> dsimp <;> ring
  right_inv q := by ext <;> dsimp <;> ring
  measurable_toFun :=
    (measurable_const.sub measurable_fst).prodMk (measurable_snd.sub measurable_const)
  measurable_invFun :=
    (measurable_const.sub measurable_fst).prodMk (measurable_snd.add measurable_const)

private lemma measurePreserving_tauEquiv :
    MeasurePreserving tauEquiv (volume : Measure (ℝ × ℝ)) volume := by
  have h1 : MeasurePreserving (fun φ : ℝ => Real.pi - φ) volume volume := by
    have h := (measurePreserving_add_left (volume : Measure ℝ) Real.pi).comp
      (Measure.measurePreserving_neg (volume : Measure ℝ))
    have heq : ((fun x => Real.pi + x) ∘ fun x => -x) = fun φ : ℝ => Real.pi - φ := by
      funext φ; simp [sub_eq_add_neg]
    rwa [heq] at h
  have h2 : MeasurePreserving (fun θ : ℝ => θ - Real.pi) volume volume :=
    measurePreserving_sub_right (volume : Measure ℝ) Real.pi
  have hprod := h1.prod h2
  rw [← Measure.volume_eq_prod] at hprod
  exact hprod

private lemma tauEquiv_preimage_QNeg : tauEquiv ⁻¹' QNeg = QPos := by
  ext ⟨φ, θ⟩
  simp only [mem_preimage, QNeg, QPos, tauEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
    mem_prod, mem_Ioo]
  constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma integral_QBox_eq_QPos_add (G : ℝ × ℝ → ℝ)
    (hG_int : IntegrableOn G QBox volume) :
    ∫ q in QBox, G q = ∫ q in QPos, (G q + G (tauEquiv q)) := by
  have hQPos_int : IntegrableOn G QPos volume :=
    hG_int.mono_set (fun ⟨φ, θ⟩ ⟨h1, h2⟩ => ⟨h1, ⟨by linarith [h2.1, Real.pi_pos], h2.2⟩⟩)
  have hQNeg_int : IntegrableOn G QNeg volume :=
    hG_int.mono_set (fun ⟨φ, θ⟩ ⟨h1, h2⟩ => ⟨h1, ⟨h2.1, by linarith [h2.2, Real.pi_pos]⟩⟩)
  have hdisj : Disjoint QPos QNeg := by
    rw [Set.disjoint_left]
    rintro ⟨φ, θ⟩ ⟨_, h1⟩ ⟨_, h2⟩
    linarith [h1.1, h2.2]
  rw [setIntegral_congr_set QBox_ae_eq,
    setIntegral_union hdisj (isOpen_Ioo.prod isOpen_Ioo).measurableSet hQPos_int hQNeg_int]
  have hneg_eq : ∫ q in QNeg, G q = ∫ q in QPos, G (tauEquiv q) := by
    rw [← tauEquiv_preimage_QNeg]
    exact (measurePreserving_tauEquiv.setIntegral_preimage_emb tauEquiv.measurableEmbedding G QNeg).symm
  have htau_int : IntegrableOn (fun q => G (tauEquiv q)) QPos volume := by
    rw [← tauEquiv_preimage_QNeg]
    exact (measurePreserving_tauEquiv.integrableOn_comp_preimage tauEquiv.measurableEmbedding).mpr hQNeg_int
  rw [hneg_eq, ← integral_add hQPos_int htau_int]

private lemma integral_odd_perturbation_zero (α : ℝ) :
    ∫ q in QPos, (eps / 2 * (5 * Real.cos q.1 ^ 3 - 3 * Real.cos q.1)) *
      Real.sin q.1 * Dα α q.1 q.2 = 0 := by
  let g1 : ℝ × ℝ → ℝ := fun q =>
    (eps / 2 * (5 * Real.cos q.1 ^ 3 - 3 * Real.cos q.1) * Real.sin q.1 * Real.sin α * Real.sin q.1) *
      Real.cos q.2
  let g2 : ℝ × ℝ → ℝ := fun q =>
    (eps / 2 * Real.cos α) * ((5 * Real.cos q.1 ^ 4 - 3 * Real.cos q.1 ^ 2) * Real.sin q.1)
  have hsplit : (fun q : ℝ × ℝ => (eps / 2 * (5 * Real.cos q.1 ^ 3 - 3 * Real.cos q.1)) *
      Real.sin q.1 * Dα α q.1 q.2) = fun q => g1 q + g2 q := by
    funext q; dsimp [g1, g2, Dα]; ring
  have hQPos_sub : QPos ⊆ Icc (0 : ℝ) Real.pi ×ˢ Icc (0 : ℝ) Real.pi :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hcont1 : Continuous g1 := by dsimp [g1]; fun_prop
  have hcont2 : Continuous g2 := by dsimp [g2]; fun_prop
  have hg1_int : IntegrableOn g1 QPos volume :=
    (hcont1.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set hQPos_sub
  have hg2_int : IntegrableOn g2 QPos volume :=
    (hcont2.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set hQPos_sub
  rw [hsplit, integral_add hg1_int hg2_int]
  have h1 : ∫ q in QPos, g1 q = 0 := by
    dsimp only [QPos] at hg1_int ⊢
    rw [Measure.volume_eq_prod] at hg1_int ⊢
    rw [setIntegral_prod g1 hg1_int]
    have hcos_int : ∫ θ in Ioo (0 : ℝ) Real.pi, Real.cos θ = 0 := by
      rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le,
        integral_cos]
      simp
    have hinner : ∀ φ : ℝ, ∫ θ in Ioo (0 : ℝ) Real.pi, g1 (φ, θ) = 0 := by
      intro φ
      dsimp [g1]
      rw [integral_const_mul, hcos_int, mul_zero]
    simp_rw [hinner]
    simp
  have h2 : ∫ q in QPos, g2 q = 0 := by
    dsimp only [QPos] at hg2_int ⊢
    rw [Measure.volume_eq_prod] at hg2_int ⊢
    rw [setIntegral_prod g2 hg2_int]
    simp only [g2, setIntegral_const, smul_eq_mul]
    rw [integral_const_mul, integral_const_mul]
    have hphi_int : ∫ φ in Ioo (0 : ℝ) Real.pi,
        (5 * Real.cos φ ^ 4 - 3 * Real.cos φ ^ 2) * Real.sin φ = 0 := by
      rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le]
      let F : ℝ → ℝ := fun φ => -Real.cos φ ^ 5 + Real.cos φ ^ 3
      have hF : ∀ φ ∈ uIcc (0 : ℝ) Real.pi,
          HasDerivAt F ((5 * Real.cos φ ^ 4 - 3 * Real.cos φ ^ 2) * Real.sin φ) φ := by
        intro φ _
        have h5 := (Real.hasDerivAt_cos φ).pow 5
        have h3 := (Real.hasDerivAt_cos φ).pow 3
        exact hasDerivAt_of_eq (hasDerivAt_congr_fun (h5.neg.add h3) rfl) (by ring)
      have hint : IntervalIntegrable (fun φ => (5 * Real.cos φ ^ 4 - 3 * Real.cos φ ^ 2) * Real.sin φ)
          volume 0 Real.pi := (by fun_prop : Continuous _).intervalIntegrable 0 Real.pi
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
      dsimp [F]
      simp
      norm_num
    rw [hphi_int, mul_zero, mul_zero]
  rw [h1, h2, add_zero]

/-! ##### 5.4 3D Spherical Coordinates on Unit Ball for `∫_Q sin φ |Dα| = 2 π` -/

private def sph (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![p 0 * Real.sin (p 1) * Real.cos (p 2),
    p 0 * Real.sin (p 1) * Real.sin (p 2),
    p 0 * Real.cos (p 1)]

private def Box3 : Set (Fin 3 → ℝ) :=
  { p | p 0 ∈ Ioo (0 : ℝ) 1 ∧ p 1 ∈ Ioo (0 : ℝ) Real.pi ∧ p 2 ∈ Ioo (-Real.pi) Real.pi }

private def Jsph (p : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![Real.sin (p 1) * Real.cos (p 2),
      p 0 * Real.cos (p 1) * Real.cos (p 2),
      -p 0 * Real.sin (p 1) * Real.sin (p 2)],
    ![Real.sin (p 1) * Real.sin (p 2),
      p 0 * Real.cos (p 1) * Real.sin (p 2),
      p 0 * Real.sin (p 1) * Real.cos (p 2)],
    ![Real.cos (p 1), -p 0 * Real.sin (p 1), 0]]

private lemma hasFDerivAt_sph (p : Fin 3 → ℝ) :
    HasFDerivAt sph (Matrix.toLin' (Jsph p)).toContinuousLinearMap p := by
  apply hasFDerivAt_pi''
  intro i
  have hr : HasFDerivAt (fun x : Fin 3 → ℝ => x 0) (ContinuousLinearMap.proj (R := ℝ) 0) p := by
    simpa using hasFDerivAt_comp_proj (0 : Fin 3) p (hasDerivAt_id (p 0))
  have hsin1 := hasFDerivAt_comp_proj (1 : Fin 3) p (Real.hasDerivAt_sin (p 1))
  have hcos1 := hasFDerivAt_comp_proj (1 : Fin 3) p (Real.hasDerivAt_cos (p 1))
  have hsin2 := hasFDerivAt_comp_proj (2 : Fin 3) p (Real.hasDerivAt_sin (p 2))
  have hcos2 := hasFDerivAt_comp_proj (2 : Fin 3) p (Real.hasDerivAt_cos (p 2))
  fin_cases i
  · refine hasFDerivAt_of_eq ((hr.mul hsin1).mul hcos2) ?_
    ext v
    change _ = (Matrix.toLin' (Jsph p) v) 0
    rw [Matrix.toLin'_apply]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Jsph]
    ring
  · refine hasFDerivAt_of_eq ((hr.mul hsin1).mul hsin2) ?_
    ext v
    change _ = (Matrix.toLin' (Jsph p) v) 1
    rw [Matrix.toLin'_apply]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Jsph]
    ring
  · refine hasFDerivAt_of_eq (hr.mul hcos1) ?_
    ext v
    change _ = (Matrix.toLin' (Jsph p) v) 2
    rw [Matrix.toLin'_apply]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Jsph]
    ring

private lemma det_Jsph (p : Fin 3 → ℝ) :
    ((Matrix.toLin' (Jsph p)).toContinuousLinearMap).det = p 0 ^ 2 * Real.sin (p 1) := by
  change LinearMap.det (Matrix.toLin' (Jsph p)) = _
  rw [LinearMap.det_toLin', Matrix.det_fin_three]
  simp [Jsph]
  linear_combination
    p 0 ^ 2 * Real.sin (p 1) ^ 3 * Real.sin_sq_add_cos_sq (p 2) +
    p 0 ^ 2 * Real.cos (p 1) ^ 2 * Real.sin (p 1) * Real.sin_sq_add_cos_sq (p 2) +
    p 0 ^ 2 * Real.sin (p 1) * Real.sin_sq_add_cos_sq (p 1)

private lemma injOn_sph : Set.InjOn sph Box3 := by
  intro p hp q hq heq
  have hsq : ∀ x : Fin 3 → ℝ, (sph x 0) ^ 2 + (sph x 1) ^ 2 + (sph x 2) ^ 2 = (x 0) ^ 2 := by
    intro x
    have h0 : sph x 0 = x 0 * Real.sin (x 1) * Real.cos (x 2) := rfl
    have h1 : sph x 1 = x 0 * Real.sin (x 1) * Real.sin (x 2) := rfl
    have h2 : sph x 2 = x 0 * Real.cos (x 1) := rfl
    rw [h0, h1, h2]
    linear_combination
      (x 0) ^ 2 * Real.sin (x 1) ^ 2 * Real.sin_sq_add_cos_sq (x 2) +
      (x 0) ^ 2 * Real.sin_sq_add_cos_sq (x 1)
  have hr2 : (p 0) ^ 2 = (q 0) ^ 2 := by rw [← hsq p, ← hsq q, heq]
  have hr_eq : p 0 = q 0 := by nlinarith [hp.1.1, hq.1.1]
  have hv_eq : vVec (p 1) (p 2) = vVec (q 1) (q 2) := by
    ext i; fin_cases i
    · have h0 : p 0 * (Real.sin (p 1) * Real.cos (p 2)) = q 0 * (Real.sin (q 1) * Real.cos (q 2)) := by
        have := congr_fun heq 0
        change p 0 * Real.sin (p 1) * Real.cos (p 2) = q 0 * Real.sin (q 1) * Real.cos (q 2) at this
        linarith
      rw [hr_eq] at h0
      exact mul_left_cancel₀ hq.1.1.ne' h0
    · have h1 : p 0 * (Real.sin (p 1) * Real.sin (p 2)) = q 0 * (Real.sin (q 1) * Real.sin (q 2)) := by
        have := congr_fun heq 1
        change p 0 * Real.sin (p 1) * Real.sin (p 2) = q 0 * Real.sin (q 1) * Real.sin (q 2) at this
        linarith
      rw [hr_eq] at h1
      exact mul_left_cancel₀ hq.1.1.ne' h1
    · have h2 : p 0 * Real.cos (p 1) = q 0 * Real.cos (q 1) := congr_fun heq 2
      rw [hr_eq] at h2
      exact mul_left_cancel₀ hq.1.1.ne' h2
  obtain ⟨h1eq, h2eq⟩ := vVec_injOn hp.2.1 hq.2.1 hp.2.2 hq.2.2 hv_eq
  ext i; fin_cases i
  · exact hr_eq
  · exact h1eq
  · exact h2eq

private lemma sph_image_Box3_ae_eq :
    (sph '' Box3 : Set (Fin 3 → ℝ)) =ᵐ[volume] WithLp.ofLp '' Metric.ball (0 : Space) 1 := by
  have hsub : sph '' Box3 ⊆ WithLp.ofLp '' Metric.ball (0 : Space) 1 := by
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨WithLp.toLp 2 (sph p), ?_, rfl⟩
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ‖WithLp.toLp 2 (sph p)‖ ^ 2 = (p 0) ^ 2 := by
      rw [norm_sq_space]
      have h0 : (WithLp.toLp 2 (sph p)) 0 = p 0 * Real.sin (p 1) * Real.cos (p 2) := rfl
      have h1 : (WithLp.toLp 2 (sph p)) 1 = p 0 * Real.sin (p 1) * Real.sin (p 2) := rfl
      have h2 : (WithLp.toLp 2 (sph p)) 2 = p 0 * Real.cos (p 1) := rfl
      rw [h0, h1, h2]
      linear_combination
        (p 0) ^ 2 * Real.sin (p 1) ^ 2 * Real.sin_sq_add_cos_sq (p 2) +
        (p 0) ^ 2 * Real.sin_sq_add_cos_sq (p 1)
    have hnorm : ‖WithLp.toLp 2 (sph p)‖ = p 0 := by
      nlinarith [norm_nonneg (WithLp.toLp 2 (sph p)), hp.1.1]
    rw [hnorm]
    exact hp.1.2
  have hdiff : (WithLp.ofLp '' Metric.ball (0 : Space) 1) \ (sph '' Box3) ⊆
      { x : Fin 3 → ℝ | x 1 = 0 } := by
    rintro x ⟨⟨y, hy, rfl⟩, hnot⟩
    rw [Metric.mem_ball, dist_zero_right] at hy
    by_contra hy1
    have hy_pos : 0 < ‖y‖ := by
      have hsq := norm_sq_space y
      have hpos_sq : 0 < ‖y‖ ^ 2 := by
        have : 0 < (y 1) ^ 2 := sq_pos_of_ne_zero hy1
        nlinarith [sq_nonneg (y 0), sq_nonneg (y 2)]
      nlinarith [norm_nonneg y]
    let r := ‖y‖
    let v : Space := (r⁻¹ : ℝ) • y
    have hv_norm : ‖v‖ = 1 := by
      dsimp [v, r]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy_pos), inv_mul_cancel₀ hy_pos.ne']
    obtain ⟨φ, hφ, θ, hθ, hv_eq⟩ := exists_vVec_of_norm_eq_one hv_norm
    have hv1_ne : Real.sin φ * Real.sin θ ≠ 0 := by
      have h1 : (vVec φ θ) 1 = v 1 := congr_arg (fun z : Space => z 1) hv_eq.symm
      change Real.sin φ * Real.sin θ = r⁻¹ * y 1 at h1
      rw [h1]
      exact mul_ne_zero (inv_ne_zero hy_pos.ne') hy1
    have hsinφ_ne : Real.sin φ ≠ 0 := left_ne_zero_of_mul hv1_ne
    have hsinθ_ne : Real.sin θ ≠ 0 := right_ne_zero_of_mul hv1_ne
    have hφ_ioo : φ ∈ Ioo (0 : ℝ) Real.pi := by
      refine ⟨lt_of_le_of_ne hφ.1 ?_, lt_of_le_of_ne hφ.2 ?_⟩
      · rintro rfl; simp at hsinφ_ne
      · rintro rfl; simp at hsinφ_ne
    have hθ_ioo : θ ∈ Ioo (-Real.pi) Real.pi := by
      refine ⟨lt_of_le_of_ne hθ.1 ?_, lt_of_le_of_ne hθ.2 ?_⟩
      · rintro rfl; simp at hsinθ_ne
      · rintro rfl; simp at hsinθ_ne
    have hmem : ![r, φ, θ] ∈ Box3 := ⟨⟨hy_pos, hy⟩, hφ_ioo, hθ_ioo⟩
    have hsph_eq : sph ![r, φ, θ] = WithLp.ofLp y := by
      have hy_eq : y = r • vVec φ θ := by
        rw [← hv_eq]; dsimp [v, r]; rw [smul_smul, mul_inv_cancel₀ hy_pos.ne', one_smul]
      ext i; fin_cases i
      · have := congr_arg (fun z : Space => z 0) hy_eq
        change r * Real.sin φ * Real.cos θ = y 0
        change y 0 = r * (Real.sin φ * Real.cos θ) at this
        linarith
      · have := congr_arg (fun z : Space => z 1) hy_eq
        change r * Real.sin φ * Real.sin θ = y 1
        change y 1 = r * (Real.sin φ * Real.sin θ) at this
        linarith
      · have := congr_arg (fun z : Space => z 2) hy_eq
        change r * Real.cos φ = y 2
        change y 2 = r * Real.cos φ at this
        linarith
    exact hnot ⟨![r, φ, θ], hmem, hsph_eq⟩
  have hemp : (sph '' Box3) \ (WithLp.ofLp '' Metric.ball (0 : Space) 1) = ∅ :=
    eq_empty_of_forall_notMem (fun x hx => hx.2 (hsub hx.1))
  exact ae_eq_set.mpr ⟨by rw [hemp, measure_empty],
    measure_mono_null hdiff (volume_coord_eq_zero 1 0)⟩

private def e3Prod : (Fin 3 → ℝ) ≃ᵐ (ℝ × (ℝ × ℝ)) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)

private lemma measurePreserving_e3Prod :
    MeasurePreserving e3Prod (volume : Measure (Fin 3 → ℝ)) volume := by
  have h1 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h2 : MeasurePreserving
      ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)
      (volume : Measure (ℝ × (Fin 2 → ℝ))) (volume : Measure (ℝ × (ℝ × ℝ))) := by
    have hp := (MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ)
    rw [← Measure.volume_eq_prod, ← Measure.volume_eq_prod] at hp
    exact hp
  exact h2.comp h1

private lemma e3Prod_apply (p : Fin 3 → ℝ) : e3Prod p = (p 0, (p 1, p 2)) := rfl

private lemma e3Prod_preimage_Box3 : e3Prod ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ QBox) = Box3 := by
  ext p
  simp only [mem_preimage, e3Prod_apply, QBox, Box3, mem_prod, mem_Ioo, mem_ofPred_eq]

private lemma integral_QBox_abs_Dα (α : ℝ) :
    ∫ q in QBox, Real.sin q.1 * |Dα α q.1 q.2| = 2 * Real.pi := by
  -- Step 1: Rotation invariance of ∫_{B^3} |⟨x, uα⟩| = ∫_{B^3} |y 2|
  have hball_rot :
      ∫ x in Metric.ball (0 : Space) 1, |inner ℝ x (uα α)| =
      ∫ y in Metric.ball (0 : Space) 1, |y 2| := by
    have himg : (frameCanon α) '' Metric.ball (0 : Space) 1 = Metric.ball (0 : Space) 1 := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [Metric.mem_ball, dist_zero_right, (frameCanon α).norm_map]
        rwa [Metric.mem_ball, dist_zero_right] at hx
      · intro hy
        refine ⟨(frameCanon α).symm y, ?_, (frameCanon α).apply_symm_apply y⟩
        rw [Metric.mem_ball, dist_zero_right, (frameCanon α).symm.norm_map]
        rwa [Metric.mem_ball, dist_zero_right] at hy
    have hmp := (frameCanon α).measurePreserving
    have hemb := (frameCanon α).toHomeomorph.isClosedEmbedding.measurableEmbedding
    have h := hmp.setIntegral_image_emb hemb (fun y : Space => |y 2|) (Metric.ball (0 : Space) 1)
    rw [himg] at h
    rw [h]
    refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet (fun x _ => ?_)
    rw [frameCanon_two]
  -- Step 2: Express ∫_{B^3} g(x) in spherical coordinates via Fin 3 → ℝ and e3Prod
  have hsph_formula : ∀ (g : Space → ℝ) (h : ℝ × ℝ → ℝ),
      Continuous h →
      (∀ p ∈ Box3, g (WithLp.toLp 2 (sph p)) = p 0 * h (p 1, p 2)) →
      ∫ x in Metric.ball (0 : Space) 1, g x =
        (∫ r in Ioo (0 : ℝ) 1, r ^ 3) * (∫ q in QBox, Real.sin q.1 * h q) := by
    intro g h hh_cont hgh
    have hmp_ofLp := PiLp.volume_preserving_ofLp (Fin 3)
    have hemb_ofLp := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding
    have h1 : ∫ x in Metric.ball (0 : Space) 1, g x =
        ∫ y in WithLp.ofLp '' Metric.ball (0 : Space) 1, g (WithLp.toLp 2 y) := by
      have := hmp_ofLp.setIntegral_image_emb hemb_ofLp (fun y : Fin 3 → ℝ => g (WithLp.toLp 2 y))
        (Metric.ball (0 : Space) 1)
      exact this.symm
    rw [h1, ← setIntegral_congr_set sph_image_Box3_ae_eq]
    have hBox3_meas : MeasurableSet Box3 := by
      have : Box3 = e3Prod ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ QBox) := e3Prod_preimage_Box3.symm
      rw [this]
      exact e3Prod.measurable (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)).measurableSet
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume hBox3_meas
      (fun p _ => (hasFDerivAt_sph p).hasFDerivWithinAt) injOn_sph]
    have hcongr : ∫ p in Box3, |((Matrix.toLin' (Jsph p)).toContinuousLinearMap).det| •
        g (WithLp.toLp 2 (sph p)) =
        ∫ p in Box3, (p 0) ^ 3 * (Real.sin (p 1) * h (p 1, p 2)) := by
      refine setIntegral_congr_fun hBox3_meas (fun p hp => ?_)
      rw [det_Jsph, hgh p hp, smul_eq_mul]
      have hnn : 0 ≤ p 0 ^ 2 * Real.sin (p 1) :=
        mul_nonneg (sq_nonneg _) (Real.sin_nonneg_of_mem_Icc (Ioo_subset_Icc_self hp.2.1))
      rw [abs_of_nonneg hnn]
      ring
    rw [hcongr, ← e3Prod_preimage_Box3]
    have hpush := measurePreserving_e3Prod.setIntegral_preimage_emb e3Prod.measurableEmbedding
      (fun z : ℝ × (ℝ × ℝ) => z.1 ^ 3 * (Real.sin z.2.1 * h z.2)) (Ioo (0 : ℝ) 1 ×ˢ QBox)
    change ∫ p in e3Prod ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ QBox),
      (e3Prod p).1 ^ 3 * (Real.sin (e3Prod p).2.1 * h (e3Prod p).2) = _
    rw [hpush]
    have hint_prod : IntegrableOn (fun z : ℝ × (ℝ × ℝ) => z.1 ^ 3 * (Real.sin z.2.1 * h z.2))
        (Ioo (0 : ℝ) 1 ×ˢ QBox) volume := by
      have hsub : Ioo (0 : ℝ) 1 ×ˢ QBox ⊆
          Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) Real.pi ×ˢ Icc (-Real.pi) Real.pi) :=
        prod_mono Ioo_subset_Icc_self (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
      have hcont : Continuous (fun z : ℝ × (ℝ × ℝ) => z.1 ^ 3 * (Real.sin z.2.1 * h z.2)) := by
        fun_prop
      exact (hcont.continuousOn.integrableOn_compact
        (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set hsub
    rw [Measure.volume_eq_prod] at hint_prod ⊢
    rw [setIntegral_prod _ hint_prod]
    simp_rw [integral_const_mul]
    rw [integral_mul_const]
  -- Apply hsph_formula to both sides of hball_rot
  have hLHS := hsph_formula (fun x => |inner ℝ x (uα α)|) (fun q => |Dα α q.1 q.2|)
    (by unfold Dα; fun_prop) (fun p hp => by
      have h1 : WithLp.toLp 2 (sph p) = (p 0) • vVec (p 1) (p 2) := by
        ext i; fin_cases i
        · change p 0 * Real.sin (p 1) * Real.cos (p 2) = p 0 * (Real.sin (p 1) * Real.cos (p 2)); ring
        · change p 0 * Real.sin (p 1) * Real.sin (p 2) = p 0 * (Real.sin (p 1) * Real.sin (p 2)); ring
        · rfl
      rw [h1, inner_smul_left, conj_trivial, real_inner_comm, inner_uα_vVec, abs_mul,
        abs_of_pos hp.1.1])
  have hRHS := hsph_formula (fun y => |y 2|) (fun q => |Real.cos q.1|)
    (by fun_prop) (fun p hp => by
      change |p 0 * Real.cos (p 1)| = p 0 * |Real.cos (p 1)|
      rw [abs_mul, abs_of_pos hp.1.1])
  have hr3 : ∫ r in Ioo (0 : ℝ) 1, r ^ 3 = 1 / 4 := by
    rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      integral_pow]
    norm_num
  have hcos_QBox : ∫ q in QBox, Real.sin q.1 * |Real.cos q.1| = 2 * Real.pi := by
    have hcont_c : Continuous (fun q : ℝ × ℝ => Real.sin q.1 * |Real.cos q.1|) := by fun_prop
    have hint : IntegrableOn (fun q : ℝ × ℝ => Real.sin q.1 * |Real.cos q.1|) QBox volume := by
      have hsub : QBox ⊆ Icc (0 : ℝ) Real.pi ×ˢ Icc (-Real.pi) Real.pi :=
        prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
      exact (hcont_c.continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set hsub
    dsimp only [QBox] at hint ⊢
    rw [Measure.volume_eq_prod] at hint ⊢
    rw [setIntegral_prod _ hint]
    simp only [setIntegral_const, smul_eq_mul]
    rw [integral_const_mul]
    have hθ_vol : volume.real (Ioo (-Real.pi) Real.pi) = 2 * Real.pi := by
      rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
      ring
    have hφ_int : ∫ φ in Ioo (0 : ℝ) Real.pi, Real.sin φ * |Real.cos φ| = 1 := by
      rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le]
      have hcont : Continuous (fun φ : ℝ => Real.sin φ * |Real.cos φ|) := by fun_prop
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 (Real.pi / 2))
        (hcont.intervalIntegrable (Real.pi / 2) Real.pi)]
      have hpart1 : ∫ φ in (0 : ℝ)..(Real.pi / 2), Real.sin φ * |Real.cos φ| = 1 / 2 := by
        have hcongr1 : ∫ φ in (0 : ℝ)..(Real.pi / 2), Real.sin φ * |Real.cos φ| =
            ∫ φ in (0 : ℝ)..(Real.pi / 2), Real.sin φ * Real.cos φ := by
          refine intervalIntegral.integral_congr (fun φ hφ => ?_)
          rw [uIcc_of_le (by linarith [Real.pi_pos])] at hφ
          rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩)]
        rw [hcongr1]
        have hF : ∀ φ ∈ uIcc (0 : ℝ) (Real.pi / 2),
            HasDerivAt (fun x => -Real.cos x ^ 2 / 2) (Real.sin φ * Real.cos φ) φ := by
          intro φ _
          have h2 := (Real.hasDerivAt_cos φ).pow 2
          exact hasDerivAt_of_eq (hasDerivAt_congr_fun (h2.neg.div_const 2) rfl) (by ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
          ((by fun_prop : Continuous _).intervalIntegrable _ _)]
        simp [Real.cos_pi_div_two]
        norm_num
      have hpart2 : ∫ φ in (Real.pi / 2)..Real.pi, Real.sin φ * |Real.cos φ| = 1 / 2 := by
        have hcongr2 : ∫ φ in (Real.pi / 2)..Real.pi, Real.sin φ * |Real.cos φ| =
            ∫ φ in (Real.pi / 2)..Real.pi, -(Real.sin φ * Real.cos φ) := by
          refine intervalIntegral.integral_congr (fun φ hφ => ?_)
          rw [uIcc_of_le (by linarith [Real.pi_pos])] at hφ
          have hcos_le : Real.cos φ ≤ 0 := by
            have := Real.cos_nonpos_of_pi_div_two_le_of_le hφ.1 (by linarith [hφ.2, Real.pi_pos])
            exact this
          rw [abs_of_nonpos hcos_le]
          ring
        rw [hcongr2]
        have hF : ∀ φ ∈ uIcc (Real.pi / 2) Real.pi,
            HasDerivAt (fun x => Real.cos x ^ 2 / 2) (-(Real.sin φ * Real.cos φ)) φ := by
          intro φ _
          have h2 := (Real.hasDerivAt_cos φ).pow 2
          exact hasDerivAt_of_eq (hasDerivAt_congr_fun (h2.div_const 2) rfl) (by ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
          ((by fun_prop : Continuous _).intervalIntegrable _ _)]
        simp [Real.cos_pi_div_two]
      rw [hpart1, hpart2]
      norm_num
    rw [hφ_int, hθ_vol, mul_one]
  rw [hLHS, hRHS, hr3, hcos_QBox] at hball_rot
  linarith

private lemma volume_Pα_eq_pi (α : ℝ) :
    volume (Pα α) = ENNReal.ofReal Real.pi := by
  rw [volume_Pα_eq_volume_Φα α]
  have hU_open : IsOpen (Uα α) := by
    have hUeq : Uα α =
        ((fun p : Fin 2 → ℝ => p 0) ⁻¹' Ioo (0 : ℝ) Real.pi ∩
          (fun p : Fin 2 → ℝ => p 1) ⁻¹' Ioo (-Real.pi) Real.pi) ∩
        (fun p : Fin 2 → ℝ => Dα α (p 0) (p 1)) ⁻¹' Ioi 0 := by
      ext p; simp [Uα, and_assoc]
    rw [hUeq]
    have h0 : Continuous (fun p : Fin 2 → ℝ => p 0) := continuous_apply 0
    have h1 : Continuous (fun p : Fin 2 → ℝ => p 1) := continuous_apply 1
    have hD : Continuous (fun p : Fin 2 → ℝ => Dα α (p 0) (p 1)) := by unfold Dα; fun_prop
    exact ((isOpen_Ioo.preimage h0).inter (isOpen_Ioo.preimage h1)).inter
      (isOpen_Ioi.preimage hD)
  have hlint := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hU_open.measurableSet
    (fun p _ => (hasFDerivAt_Φα α p).hasFDerivWithinAt) (injOn_Φα α) (fun _ => (1 : ENNReal))
  simp only [setLIntegral_one, mul_one] at hlint
  rw [hlint]
  have hcongr_l :
      ∫⁻ p in Uα α, ENNReal.ofReal |((Matrix.toLin' (JΦ α p)).toContinuousLinearMap).det| =
      ∫⁻ p in Uα α, ENNReal.ofReal (fPoly (Real.cos (p 0)) * Real.sin (p 0) * Dα α (p 0) (p 1)) := by
    refine setLIntegral_congr_fun hU_open.measurableSet (fun p hp => ?_)
    rw [det_JΦ]
    have hfpos : 0 ≤ fPoly (Real.cos (p 0)) := by linarith [(fPoly_bounds (cos_mem_Icc1 (p 0))).1]
    have hsinpos : 0 ≤ Real.sin (p 0) := Real.sin_nonneg_of_mem_Icc (Ioo_subset_Icc_self hp.1)
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg hfpos hsinpos) hp.2.2.le)]
  rw [hcongr_l]
  let integrand : (Fin 2 → ℝ) → ℝ :=
    fun p => fPoly (Real.cos (p 0)) * Real.sin (p 0) * Dα α (p 0) (p 1)
  have hint_U : IntegrableOn integrand (Uα α) volume := by
    have hcont : Continuous integrand := by unfold integrand fPoly Dα; fun_prop
    let box2 : Set (Fin 2 → ℝ) := Set.univ.pi ![Icc (0 : ℝ) Real.pi, Icc (-Real.pi) Real.pi]
    have hbox : IsCompact box2 :=
      isCompact_univ_pi (fun i => by fin_cases i <;> exact isCompact_Icc)
    have hsub : Uα α ⊆ box2 := by
      intro p hp i _
      fin_cases i
      · exact Ioo_subset_Icc_self hp.1
      · exact Ioo_subset_Icc_self hp.2.1
    exact (hcont.continuousOn.integrableOn_compact hbox).mono_set hsub
  have hnn_U : (0 : (Fin 2 → ℝ) → ℝ) ≤ᵐ[volume.restrict (Uα α)] integrand := by
    rw [EventuallyLE, ae_restrict_iff' hU_open.measurableSet]
    exact Eventually.of_forall (fun p hp =>
      mul_nonneg (mul_nonneg (by linarith [(fPoly_bounds (cos_mem_Icc1 (p 0))).1])
        (Real.sin_nonneg_of_mem_Icc (Ioo_subset_Icc_self hp.1))) hp.2.2.le)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_U hnn_U]
  congr 1
  -- Push integral from Fin 2 → ℝ to ℝ × ℝ
  let UProd : Set (ℝ × ℝ) := { q | q ∈ QBox ∧ 0 < Dα α q.1 q.2 }
  have hpreU : MeasurableEquiv.finTwoArrow ⁻¹' UProd = Uα α := by
    ext p
    simp only [mem_preimage, UProd, QBox, Uα, MeasurableEquiv.finTwoArrow_apply,
      mem_ofPred_eq, mem_prod, and_assoc]
  let G : ℝ × ℝ → ℝ := fun q => fPoly (Real.cos q.1) * Real.sin q.1 * max (Dα α q.1 q.2) 0
  have hG_int_Q : IntegrableOn G QBox volume := by
    have hsub : QBox ⊆ Icc (0 : ℝ) Real.pi ×ˢ Icc (-Real.pi) Real.pi :=
      prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
    have hcont : Continuous G := by unfold G fPoly Dα; fun_prop
    exact (hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hsub
  have hstep1 : ∫ p in Uα α, integrand p = ∫ q in QBox, G q := by
    rw [← hpreU]
    have hpush := (volume_preserving_finTwoArrow ℝ).setIntegral_preimage_emb
      MeasurableEquiv.finTwoArrow.measurableEmbedding
      (fun q : ℝ × ℝ => fPoly (Real.cos q.1) * Real.sin q.1 * Dα α q.1 q.2) UProd
    change ∫ p in MeasurableEquiv.finTwoArrow ⁻¹' UProd,
      fPoly (Real.cos (MeasurableEquiv.finTwoArrow p).1) *
        Real.sin (MeasurableEquiv.finTwoArrow p).1 *
        Dα α (MeasurableEquiv.finTwoArrow p).1 (MeasurableEquiv.finTwoArrow p).2 = _
    rw [hpush]
    have hQ_meas : MeasurableSet QBox := (isOpen_Ioo.prod isOpen_Ioo).measurableSet
    have hUProd_meas : MeasurableSet UProd := by
      have hUeq : UProd = QBox ∩ (fun q : ℝ × ℝ => Dα α q.1 q.2) ⁻¹' Ioi 0 := by
        ext q; simp [UProd]
      rw [hUeq]
      have hDcont : Continuous (fun q : ℝ × ℝ => Dα α q.1 q.2) := by unfold Dα; fun_prop
      exact ((isOpen_Ioo.prod isOpen_Ioo).inter (isOpen_Ioi.preimage hDcont)).measurableSet
    have hQ_eq : QBox = UProd ∪ (QBox \ UProd) := by
      ext q
      simp only [mem_union, Set.mem_sdiff, UProd, mem_ofPred_eq]
      tauto
    have hUProd_sub : UProd ⊆ QBox := fun q hq => hq.1
    have hcompl_zero : ∫ q in QBox \ UProd, G q = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero (fun q hq => ?_)
      have hle : Dα α q.1 q.2 ≤ 0 := by
        by_contra hpos
        push Not at hpos
        exact hq.2 ⟨hq.1, hpos⟩
      dsimp [G]
      rw [max_eq_right hle, mul_zero]
    have hU_congr : ∫ q in UProd, fPoly (Real.cos q.1) * Real.sin q.1 * Dα α q.1 q.2 =
        ∫ q in UProd, G q := by
      refine setIntegral_congr_fun hUProd_meas (fun q hq => ?_)
      dsimp [G]
      rw [max_eq_left hq.2.le]
    rw [hU_congr, hQ_eq, setIntegral_union disjoint_sdiff_self_right (hQ_meas.diff hUProd_meas)
      (hG_int_Q.mono_set hUProd_sub) (hG_int_Q.mono_set sdiff_subset),
      hcompl_zero, add_zero]
  rw [hstep1, integral_QBox_eq_QPos_add G hG_int_Q]
  have hpair : ∀ q : ℝ × ℝ,
      G q + G (tauEquiv q) =
        Real.sin q.1 * |Dα α q.1 q.2| +
          (eps / 2 * (5 * Real.cos q.1 ^ 3 - 3 * Real.cos q.1)) * Real.sin q.1 * Dα α q.1 q.2 := by
    intro ⟨φ, θ⟩
    dsimp [G, tauEquiv]
    have hsin_pi : Real.sin (Real.pi - φ) = Real.sin φ := Real.sin_pi_sub φ
    have hcos_pi : Real.cos (Real.pi - φ) = -Real.cos φ := Real.cos_pi_sub φ
    have hcos_sub_pi : Real.cos (θ - Real.pi) = -Real.cos θ := by
      rw [Real.cos_sub, Real.cos_pi, Real.sin_pi]; ring
    have hD_neg : Dα α (Real.pi - φ) (θ - Real.pi) = -Dα α φ θ := by
      unfold Dα; rw [hsin_pi, hcos_pi, hcos_sub_pi]; ring
    have hf_neg : fPoly (-Real.cos φ) = 1 - eps / 2 * (5 * Real.cos φ ^ 3 - 3 * Real.cos φ) := by
      unfold fPoly; ring
    rw [hsin_pi, hcos_pi, hD_neg, hf_neg]
    unfold fPoly
    rcases le_total 0 (Dα α φ θ) with hd | hd
    · rw [max_eq_left hd, max_eq_right (by linarith : -Dα α φ θ ≤ 0), abs_of_nonneg hd]; ring
    · rw [max_eq_right hd, max_eq_left (by linarith : 0 ≤ -Dα α φ θ), abs_of_nonpos hd]; ring
  have hQPos_sub : QPos ⊆ Icc (0 : ℝ) Real.pi ×ˢ Icc (0 : ℝ) Real.pi :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hQPos_meas : MeasurableSet QPos := (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  have hcont_abs : Continuous (fun q : ℝ × ℝ => Real.sin q.1 * |Dα α q.1 q.2|) := by
    unfold Dα; fun_prop
  have hcont_odd : Continuous
      (fun q : ℝ × ℝ => (eps / 2 * (5 * Real.cos q.1 ^ 3 - 3 * Real.cos q.1)) *
        Real.sin q.1 * Dα α q.1 q.2) := by
    unfold Dα; fun_prop
  have habs_int_Q : IntegrableOn (fun q : ℝ × ℝ => Real.sin q.1 * |Dα α q.1 q.2|) QBox volume :=
    (hcont_abs.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have habs_int_QPos : IntegrableOn (fun q : ℝ × ℝ => Real.sin q.1 * |Dα α q.1 q.2|) QPos volume :=
    (hcont_abs.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set hQPos_sub
  have hodd_int_QPos : IntegrableOn
      (fun q : ℝ × ℝ => (eps / 2 * (5 * Real.cos q.1 ^ 3 - 3 * Real.cos q.1)) *
        Real.sin q.1 * Dα α q.1 q.2) QPos volume :=
    (hcont_odd.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set hQPos_sub
  calc
    ∫ q in QPos, (G q + G (tauEquiv q))
        = ∫ q in QPos, (Real.sin q.1 * |Dα α q.1 q.2| +
            (eps / 2 * (5 * Real.cos q.1 ^ 3 - 3 * Real.cos q.1)) * Real.sin q.1 * Dα α q.1 q.2) :=
          setIntegral_congr_fun hQPos_meas (fun q _ => hpair q)
    _ = (∫ q in QPos, Real.sin q.1 * |Dα α q.1 q.2|) +
          (∫ q in QPos, (eps / 2 * (5 * Real.cos q.1 ^ 3 - 3 * Real.cos q.1)) *
            Real.sin q.1 * Dα α q.1 q.2) := integral_add habs_int_QPos hodd_int_QPos
    _ = ∫ q in QPos, Real.sin q.1 * |Dα α q.1 q.2| := by
          rw [integral_odd_perturbation_zero, add_zero]
    _ = Real.pi := by
          have hdouble : ∫ q in QBox, Real.sin q.1 * |Dα α q.1 q.2| =
              2 * ∫ q in QPos, Real.sin q.1 * |Dα α q.1 q.2| := by
            rw [integral_QBox_eq_QPos_add (fun q => Real.sin q.1 * |Dα α q.1 q.2|) habs_int_Q]
            have hsym : ∀ q : ℝ × ℝ,
                Real.sin q.1 * |Dα α q.1 q.2| +
                  Real.sin (tauEquiv q).1 * |Dα α (tauEquiv q).1 (tauEquiv q).2| =
                2 * (Real.sin q.1 * |Dα α q.1 q.2|) := by
              intro ⟨φ, θ⟩
              dsimp [tauEquiv]
              have hsin_pi : Real.sin (Real.pi - φ) = Real.sin φ := Real.sin_pi_sub φ
              have hcos_pi : Real.cos (Real.pi - φ) = -Real.cos φ := Real.cos_pi_sub φ
              have hcos_sub_pi : Real.cos (θ - Real.pi) = -Real.cos θ := by
                rw [Real.cos_sub, Real.cos_pi, Real.sin_pi]; ring
              have hD_neg : Dα α (Real.pi - φ) (θ - Real.pi) = -Dα α φ θ := by
                unfold Dα; rw [hsin_pi, hcos_pi, hcos_sub_pi]; ring
              rw [hsin_pi, hD_neg, abs_neg]
              ring
            rw [setIntegral_congr_fun hQPos_meas (fun q _ => hsym q), integral_const_mul]
          linarith [integral_QBox_abs_Dα α]

private lemma volume_project_frame_KBody (frame : Space ≃ₗᵢ[ℝ] Space) :
    volume ((project ∘ frame) '' KBody) = ENNReal.ofReal Real.pi := by
  obtain ⟨α, hα⟩ := volume_project_frame_KBody_eq_canon frame
  rw [hα]
  exact volume_Pα_eq_pi α

private lemma part1_body :
    ∃ K : Set Space,
      IsCompact K ∧
      Convex ℝ K ∧
      (interior K).Nonempty ∧
      (∀ (c : Space) (r : ℝ), K ≠ Metric.closedBall c r) ∧
      (∃ u v : Space, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ dirWidth K u ≠ dirWidth K v) ∧
      (∀ frame : Space ≃ₗᵢ[ℝ] Space,
        volume ((project ∘ frame) '' K) = ENNReal.ofReal Real.pi) :=
  ⟨KBody, isCompact_KBody, convex_KBody, interior_KBody_nonempty,
    not_closedBall_KBody, exists_dirWidth_ne, volume_project_frame_KBody⟩

end

end OMA.Proof_mo_158458_c2

theorem OMA.solution : type_of% @OMA.S_mo_158458_c2.main :=
  OMA.Proof_mo_158458_c2.part1_body
