import OMAStatements.S_arxiv_2003_13632_c2
import Mathlib

/-!
Proof of arxiv-2003.13632-c2. The statement is the last Proposition of Section 5 of F. Higgs,
SLE scaling limits for a Laplacian random growth model, https://arxiv.org/abs/2003.13632 .

Source of the argument: own proof. The paper sketches a comparison through the reverse Loewner equation; here
the comparison of an arbitrary particle with the slit is made by the classical length-area principle.
Let J z = z + 1/z and a = cos (beta/2) ^ 2. The map t given by J (t z) + 2 = a (J z + 2) is the inverse of the
slit map with base angle beta. F = f o t is injective on the exterior disc without the real axis, |F| tends
to 1 at the unit circle, and F z = A z + O(1) with A = exp(c) a. Comparing the lengths of the images of the
rays with the area of the image in the metric |dw|/|w| gives (A R - M)^2 <= R (A R + M) for large R, so A <= 1, that is
cos (beta/2)^2 <= exp(-c), with equality for the slit. The slit map itself is written down explicitly.
-/

namespace OMA.P_arxiv_2003_13632_c2

open OMA.S_arxiv_2003_13632_c2
open Filter Topology MeasureTheory
open scoped ENNReal ComplexConjugate

noncomputable def J (z : ℂ) : ℂ := z + z⁻¹

lemma ne_zero_of_ext {z : ℂ} (hz : 1 < ‖z‖) : z ≠ 0 := by
  rintro rfl
  simp at hz
  linarith

lemma J_inj {z w : ℂ} (hz : 1 < ‖z‖) (hw : 1 < ‖w‖) (h : J z = J w) : z = w := by
  have hz0 := ne_zero_of_ext hz
  have hw0 := ne_zero_of_ext hw
  have h1 : (z - w) * (z * w - 1) = 0 := by
    unfold J at h
    field_simp at h
    linear_combination h
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact sub_eq_zero.mp h2
  · exfalso
    have h3 : ‖z * w‖ = 1 := by rw [sub_eq_zero.mp h2]; simp
    rw [norm_mul] at h3
    nlinarith

lemma J_real {z : ℂ} (hz : z ≠ 0) {x : ℝ} (hx : |x| ≤ 2) (h : J z = (x : ℂ)) : ‖z‖ = 1 := by
  have h1 : z * z - x * z + 1 = 0 := by
    unfold J at h
    field_simp at h
    linear_combination h
  have hre := congrArg Complex.re h1
  have him := congrArg Complex.im h1
  simp at hre him
  have hx2 : x ^ 2 ≤ 4 := by
    have := abs_le.mp hx
    nlinarith
  have h2 : z.re ^ 2 + z.im ^ 2 = 1 := by
    by_cases hi : z.im = 0
    · rw [hi] at hre
      have e1 : (z.re - x / 2) ^ 2 + (1 - x ^ 2 / 4) = 0 := by nlinarith
      have e2 : (z.re - x / 2) ^ 2 = 0 := by nlinarith [sq_nonneg (z.re - x / 2)]
      have e3 : z.re = x / 2 := by
        have := pow_eq_zero_iff (two_ne_zero) |>.mp e2
        linarith
      rw [hi, e3]
      nlinarith
    · have : z.re = x / 2 := by
        have : z.im * (2 * z.re - x) = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h hi
        · linarith
      rw [this] at hre ⊢
      nlinarith
  have h3 : ‖z‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; nlinarith
  nlinarith [norm_nonneg z]

lemma J_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) : J z = ((2 * z.re : ℝ) : ℂ) := by
  have h1 : z⁻¹ = conj z := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hz]; simp
  unfold J
  rw [h1, Complex.add_conj]

lemma abs_two_re {z : ℂ} (hz : ‖z‖ = 1) : |2 * z.re| ≤ 2 := by
  have := Complex.abs_re_le_norm z
  rw [abs_mul, abs_two]
  linarith

lemma J_surj (v : ℂ) (hv : ∀ x : ℝ, |x| ≤ 2 → v ≠ (x : ℂ)) : ∃ z : ℂ, 1 < ‖z‖ ∧ J z = v := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (v ^ 2 - 4) (n := 2) (by norm_num)
  have h1 : ((v + s) / 2) * ((v - s) / 2) = 1 := by
    linear_combination (-1 / 4) * hs
  set z := (v + s) / 2 with hz
  have hz0 : z ≠ 0 := left_ne_zero_of_mul_eq_one h1
  have hinv : z⁻¹ = (v - s) / 2 := inv_eq_of_mul_eq_one_right h1
  have hJ : J z = v := by
    unfold J; rw [hinv, hz]; ring
  have hJ' : J z⁻¹ = v := by
    unfold J at hJ ⊢; rw [inv_inv, add_comm]; exact hJ
  have hn1 : ‖z‖ ≠ 1 := by
    intro h
    exact hv _ (abs_two_re h) (by rw [← hJ, J_of_norm_one h])
  rcases lt_or_gt_of_ne hn1 with h | h
  · refine ⟨z⁻¹, ?_, hJ'⟩
    rw [norm_inv]
    exact (one_lt_inv₀ (norm_pos_iff.mpr hz0)).mpr h
  · exact ⟨z, h, hJ⟩

lemma J_strict {z : ℂ} (hz : 1 < ‖z‖) : HasStrictDerivAt J (1 - (z ^ 2)⁻¹) z ∧ (1 - (z ^ 2)⁻¹ : ℂ) ≠ 0 := by
  have hz0 := ne_zero_of_ext hz
  constructor
  · have := (hasStrictDerivAt_id z).add (hasStrictDerivAt_inv hz0)
    simpa [J, sub_eq_add_neg, Pi.add_def] using! this
  · intro h
    have h1 : z ^ 2 = 1 := by
      have : (z ^ 2)⁻¹ = 1 := by linear_combination -h
      simpa using this
    have h2 : ‖z‖ ^ 2 = 1 := by rw [← norm_pow, h1]; simp
    nlinarith

open Classical in
noncomputable def Jinv (v : ℂ) : ℂ := if h : ∃ z : ℂ, 1 < ‖z‖ ∧ J z = v then h.choose else 0

lemma Jinv_spec {v : ℂ} (h : ∃ z : ℂ, 1 < ‖z‖ ∧ J z = v) : 1 < ‖Jinv v‖ ∧ J (Jinv v) = v := by
  unfold Jinv
  rw [dif_pos h]
  exact h.choose_spec

lemma Jinv_J {z : ℂ} (hz : 1 < ‖z‖) : Jinv (J z) = z := by
  have := Jinv_spec ⟨z, hz, rfl⟩
  exact J_inj this.1 hz this.2

lemma isOpen_ext : IsOpen {z : ℂ | 1 < ‖z‖} := isOpen_lt continuous_const continuous_norm

lemma Jinv_diff {v : ℂ} (h : ∃ z : ℂ, 1 < ‖z‖ ∧ J z = v) : DifferentiableAt ℂ Jinv v := by
  obtain ⟨z, hz, rfl⟩ := h
  obtain ⟨hd, hne⟩ := J_strict hz
  have hmap : map J (𝓝 z) = 𝓝 (J z) := hd.map_nhds_eq hne
  have hev : ∀ᶠ w in 𝓝 z, 1 < ‖w‖ := isOpen_ext.mem_nhds hz
  have hcont : ContinuousAt Jinv (J z) := by
    unfold ContinuousAt
    rw [← hmap, Jinv_J hz, tendsto_map'_iff]
    refine tendsto_id.congr' ?_
    filter_upwards [hev] with w hw
    simp [Jinv_J hw]
  have hd' : HasDerivAt J (1 - (z ^ 2)⁻¹) (Jinv (J z)) := by
    rw [Jinv_J hz]; exact hd.hasDerivAt
  refine (HasDerivAt.of_local_left_inverse hcont hd' hne ?_).differentiableAt
  rw [← hmap, eventually_map]
  filter_upwards [hev] with w hw
  rw [Jinv_J hw]

lemma J_im (z : ℂ) : (J z).im = z.im * (1 - (‖z‖ ^ 2)⁻¹) := by
  unfold J
  rw [Complex.add_im, Complex.inv_im, Complex.normSq_eq_norm_sq]
  ring

lemma J_im_ne {z : ℂ} (hz : 1 < ‖z‖) (hi : z.im ≠ 0) : (J z).im ≠ 0 := by
  rw [J_im z]
  refine mul_ne_zero hi ?_
  have h1 : 1 < ‖z‖ ^ 2 := by nlinarith
  have := inv_lt_one_of_one_lt₀ h1
  linarith

/-- limit from outside along a ray -/
lemma ray_tendsto {z : ℂ} (hz : 1 ≤ ‖z‖) :
    Tendsto (fun r : ℝ => (r : ℂ) * z) (𝓝[>] 1) (𝓝[{z : ℂ | 1 < ‖z‖}] z) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have : Tendsto (fun r : ℝ => (r : ℂ) * z) (𝓝 1) (𝓝 (((1 : ℝ) : ℂ) * z)) :=
      (Complex.continuous_ofReal.mul continuous_const).tendsto 1
    simp only [Complex.ofReal_one, one_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : (1 : ℝ) < r := hr
    show 1 < ‖(r : ℂ) * z‖
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    nlinarith

lemma ext_sub : {z : ℂ | 1 < ‖z‖} ⊆ {z : ℂ | 1 ≤ ‖z‖} :=
  fun z (h : 1 < ‖z‖) => (le_of_lt h : 1 ≤ ‖z‖)

lemma norm_ge_of_ext {g : ℂ → ℂ} (hg : ContinuousOn g {z | 1 ≤ ‖z‖})
    (h : ∀ z, 1 < ‖z‖ → 1 < ‖g z‖) {z : ℂ} (hz : 1 ≤ ‖z‖) : 1 ≤ ‖g z‖ := by
  have h1 : Tendsto g (𝓝[{z : ℂ | 1 < ‖z‖}] z) (𝓝 (g z)) :=
    (hg z hz).mono_left (nhdsWithin_mono _ ext_sub)
  have h2 := (h1.comp (ray_tendsto hz)).norm
  refine ge_of_tendsto h2 ?_
  have h3 := (tendsto_nhdsWithin_iff.mp (ray_tendsto hz)).2
  filter_upwards [h3] with r hr
  exact (h _ hr).le

/-- A boundary point whose image is not in the closure of the particle is sent to the unit circle. -/
lemma boundary_norm {P : Set ℂ} {c : ℝ} {f : ℂ → ℂ} (hf : IsAttachingMap P c f) {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (hP : f ζ ∉ closure P) : ‖f ζ‖ = 1 := by
  have hge : 1 ≤ ‖f ζ‖ := norm_ge_of_ext hf.continuousOn (fun z hz => (hf.bijOn.mapsTo hz).1) hζ.ge
  by_contra hne
  have hgt : 1 < ‖f ζ‖ := lt_of_le_of_ne hge (Ne.symm hne)
  obtain ⟨z0, hz0, hfz⟩ := hf.bijOn.surjOn ⟨hgt, fun h => hP (subset_closure h)⟩
  have hz0' : 1 < ‖z0‖ := hz0
  have han : AnalyticAt ℂ f z0 :=
    hf.differentiableOn.analyticAt (isOpen_ext.mem_nhds hz0')
  have hev : ∀ᶠ w in 𝓝 z0, 1 < ‖w‖ := isOpen_ext.mem_nhds hz0'
  rcases han.eventually_constant_or_nhds_le_map_nhds with hc | hle
  · have h1 : ∀ᶠ w in 𝓝 z0, w = z0 := by
      filter_upwards [hc, hev] with w hw hw'
      exact hf.bijOn.injOn hw' hz0 hw
    have h2 : ∀ᶠ w in 𝓝[≠] z0, w = z0 := h1.filter_mono nhdsWithin_le_nhds
    have h3 : ∀ᶠ w in 𝓝[≠] z0, w ≠ z0 := self_mem_nhdsWithin
    obtain ⟨w, hw, hw'⟩ := (h2.and h3).exists
    exact hw' hw
  · have hne' : ζ ≠ z0 := by rintro rfl; linarith
    obtain ⟨U, V, hU, hV, hzU, hzV, hUV⟩ := t2_separation hne'
    have hVn : {w : ℂ | w ∈ V ∧ 1 < ‖w‖} ∈ 𝓝 z0 := (hV.mem_nhds hzV |> fun h => inter_mem h hev)
    have him : f '' {w : ℂ | w ∈ V ∧ 1 < ‖w‖} ∈ 𝓝 (f ζ) := by
      rw [← hfz]; exact hle (image_mem_map hVn)
    have h1 : Tendsto f (𝓝[{z : ℂ | 1 < ‖z‖}] ζ) (𝓝 (f ζ)) :=
      (hf.continuousOn ζ hζ.ge).mono_left (nhdsWithin_mono _ ext_sub)
    have h2 := (ray_tendsto hζ.ge)
    have h3 := h2.eventually (h1.eventually him)
    have h4 := h2.eventually (nhdsWithin_le_nhds (hU.mem_nhds hzU))
    have h5 := (tendsto_nhdsWithin_iff.mp h2).2
    obtain ⟨r, ⟨hr1, hr2⟩, hr3⟩ := ((h3.and h4).and h5).exists
    obtain ⟨w, ⟨hwV, hw1⟩, hw⟩ := hr1
    have : w = (r : ℂ) * ζ := hf.bijOn.injOn hw1 hr3 hw
    exact Set.disjoint_left.mp hUV hr2 (this ▸ hwV)

/-- the unit vector of angle `y` -/
noncomputable def ee (y : ℝ) : ℂ := Real.cos y + Real.sin y * Complex.I

lemma norm_ee (y : ℝ) : ‖ee y‖ = 1 := by
  have := Complex.norm_exp_ofReal_mul_I y
  rw [Complex.exp_mul_I] at this
  simpa [ee] using this

lemma ee_re (y : ℝ) : (ee y).re = Real.cos y := by simp [ee, Complex.cos_ofReal_re, Complex.sin_ofReal_im]

lemma ee_im (y : ℝ) : (ee y).im = Real.sin y := by simp [ee, Complex.cos_ofReal_im, Complex.sin_ofReal_re]

def DD : Set ℂ := {z | 1 < ‖z‖ ∧ z.im ≠ 0}

lemma isOpen_DD : IsOpen DD :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_ne_fun Complex.continuous_im continuous_const)

lemma norm_ray {r y : ℝ} (hr : 0 ≤ r) : ‖(r : ℂ) * ee y‖ = r := by
  rw [norm_mul, norm_ee, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, mul_one]

lemma sin_ne {y : ℝ} (hy : y ∈ Set.Ioo (-Real.pi) Real.pi) (hy0 : y ≠ 0) : Real.sin y ≠ 0 := by
  rcases lt_or_gt_of_ne hy0 with h | h
  · exact (Real.sin_neg_of_neg_of_neg_pi_lt h hy.1).ne
  · exact (Real.sin_pos_of_pos_of_lt_pi h hy.2).ne'

lemma ray_mem {r y : ℝ} (hr : 1 < r) (hy : y ∈ Set.Ioo (-Real.pi) Real.pi) (hy0 : y ≠ 0) :
    (r : ℂ) * ee y ∈ DD := by
  refine ⟨by rw [norm_ray (by linarith)]; exact hr, ?_⟩
  rw [Complex.im_ofReal_mul, ee_im]
  exact mul_ne_zero (by linarith) (sin_ne hy hy0)

lemma det_mul_complex (a : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ : ℂ →L[ℝ] ℂ).det = ‖a‖ ^ 2 := by
  have h : ((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ : ℂ →L[ℝ] ℂ).det =
      Algebra.norm ℝ a := by
    rw [ContinuousLinearMap.det, Algebra.norm_apply]
    congr 1
    ext z
    simp [mul_comm]
  rw [h, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]

/-- length estimate along one ray -/
lemma ray_length {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F DD) (hF1 : ∀ z ∈ DD, 1 < ‖F z‖)
    {y : ℝ} (hy : y ∈ Set.Ioo (-Real.pi) Real.pi) (hy0 : y ≠ 0)
    (hb : Tendsto (fun r : ℝ => ‖F (r * ee y)‖) (𝓝[>] 1) (𝓝 1)) {R : ℝ} (hR : 1 < R) :
    ENNReal.ofReal (Real.log (‖F (R * ee y)‖ ^ 2) - Real.log R) ≤
      ∫⁻ r in Set.Ioc 1 R, ENNReal.ofReal
        (r * (‖deriv F ((r : ℂ) * ee y)‖ ^ 2 / ‖F ((r : ℂ) * ee y)‖ ^ 2)) := by
  set φ : ℝ → ℝ := fun r => r * (‖deriv F ((r : ℂ) * ee y)‖ ^ 2 / ‖F ((r : ℂ) * ee y)‖ ^ 2) with hφ
  set g : ℝ → ℝ := fun r => Real.log (‖F ((r : ℂ) * ee y)‖ ^ 2) - Real.log r with hg
  have hmem : ∀ r : ℝ, 1 < r → (r : ℂ) * ee y ∈ DD := fun r hr => ray_mem hr hy hy0
  have hray : ∀ r : ℝ, HasDerivAt (fun r : ℝ => (r : ℂ) * ee y) (ee y) r := by
    intro r
    simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const (ee y)
  have hderF : ∀ r : ℝ, 1 < r →
      HasDerivAt (fun r : ℝ => F ((r : ℂ) * ee y)) (deriv F ((r : ℂ) * ee y) * ee y) r := by
    intro r hr
    have h1 : HasDerivAt F (deriv F ((r : ℂ) * ee y)) ((r : ℂ) * ee y) :=
      ((hF _ (hmem r hr)).differentiableAt (isOpen_DD.mem_nhds (hmem r hr))).hasDerivAt
    exact h1.comp_of_eq r (hray r) rfl
  have hpos : ∀ r : ℝ, 1 < r → 0 < ‖F ((r : ℂ) * ee y)‖ := fun r hr => by
    linarith [hF1 _ (hmem r hr)]
  have hdg : ∀ r : ℝ, 1 < r → HasDerivAt g
      (2 * inner ℝ (F ((r : ℂ) * ee y)) (deriv F ((r : ℂ) * ee y) * ee y) / ‖F ((r : ℂ) * ee y)‖ ^ 2 - r⁻¹) r := by
    intro r hr
    have h1 := (hderF r hr).norm_sq
    have h2 := h1.log (pow_pos (hpos r hr) 2).ne'
    exact h2.sub (Real.hasDerivAt_log (by linarith))
  have hle : ∀ r : ℝ, 1 < r →
      2 * inner ℝ (F ((r : ℂ) * ee y)) (deriv F ((r : ℂ) * ee y) * ee y) / ‖F ((r : ℂ) * ee y)‖ ^ 2 - r⁻¹ ≤ φ r := by
    intro r hr
    have hr0 : 0 < r := by linarith
    have hp := hpos r hr
    have h1 : inner ℝ (F ((r : ℂ) * ee y)) (deriv F ((r : ℂ) * ee y) * ee y) ≤
        ‖F ((r : ℂ) * ee y)‖ * ‖deriv F ((r : ℂ) * ee y)‖ := by
      refine (real_inner_le_norm _ _).trans ?_
      rw [norm_mul, norm_ee, mul_one]
    set a := ‖F ((r : ℂ) * ee y)‖ with ha
    set b := ‖deriv F ((r : ℂ) * ee y)‖ with hb'
    have h2 : 2 * inner ℝ (F ((r : ℂ) * ee y)) (deriv F ((r : ℂ) * ee y) * ee y) / a ^ 2 ≤ 2 * (b / a) := by
      rw [div_le_iff₀ (by positivity)]
      have : 2 * (b / a) * a ^ 2 = 2 * (a * b) := by field_simp
      rw [this]; linarith
    have h3 : 2 * (b / a) - r⁻¹ ≤ r * (b ^ 2 / a ^ 2) := by
      have : r * (b ^ 2 / a ^ 2) - (2 * (b / a) - r⁻¹) = r⁻¹ * (r * (b / a) - 1) ^ 2 := by
        field_simp; ring
      have h4 : 0 ≤ r⁻¹ * (r * (b / a) - 1) ^ 2 := by positivity
      linarith
    exact (sub_le_sub_right h2 _).trans h3
  have hcontφ : ContinuousOn φ (Set.Ioi 1) := by
    have hd : ContinuousOn (deriv F) DD := (hF.deriv isOpen_DD).continuousOn
    have hmap : Set.MapsTo (fun r : ℝ => (r : ℂ) * ee y) (Set.Ioi 1) DD := fun r hr => hmem r hr
    have hc : ContinuousOn (fun r : ℝ => (r : ℂ) * ee y) (Set.Ioi 1) :=
      (Complex.continuous_ofReal.mul continuous_const).continuousOn
    refine continuousOn_id.mul ((((hd.comp hc hmap).norm).pow 2).div (((hF.continuousOn.comp hc hmap).norm).pow 2) ?_)
    intro r hr
    exact (pow_pos (hpos r hr) 2).ne'
  have key : ∀ ρ : ℝ, 1 < ρ → ρ < R → ENNReal.ofReal (g R - g ρ) ≤ ∫⁻ r in Set.Ioc 1 R, ENNReal.ofReal (φ r) := by
    intro ρ hρ hρR
    have hsub : Set.Icc ρ R ⊆ Set.Ioi 1 := fun x hx => lt_of_lt_of_le hρ hx.1
    have hint : IntegrableOn φ (Set.Icc ρ R) := (hcontφ.mono hsub).integrableOn_Icc
    have h1 := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hρR.le
      (fun x hx => (hdg x (hsub hx)).continuousAt.continuousWithinAt)
      (fun x hx => (hdg x (hρ.trans hx.1)).hasDerivWithinAt) hint
      (fun x hx => hle x (hρ.trans hx.1))
    rw [intervalIntegral.integral_of_le hρR.le] at h1
    refine (ENNReal.ofReal_le_ofReal h1).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal (hint.mono_set Set.Ioc_subset_Icc_self)]
    · exact lintegral_mono_set (Set.Ioc_subset_Ioc_left hρ.le)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have : 1 < x := hρ.trans hx.1
      simp only [hφ, Pi.zero_apply]
      positivity
  have hlim : Tendsto (fun ρ : ℝ => ENNReal.ofReal (g R - g ρ)) (𝓝[>] 1) (𝓝 (ENNReal.ofReal (g R - 0))) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.sub ?_)
    have h1 : Tendsto (fun ρ : ℝ => Real.log (‖F ((ρ : ℂ) * ee y)‖ ^ 2)) (𝓝[>] 1) (𝓝 (Real.log (1 ^ 2))) :=
      ((Real.continuousAt_log (by norm_num)).tendsto).comp (hb.pow 2)
    have h2 : Tendsto Real.log (𝓝[>] 1) (𝓝 (Real.log 1)) :=
      (Real.continuousAt_log one_ne_zero).tendsto.mono_left nhdsWithin_le_nhds
    have h3 := h1.sub h2
    rw [one_pow, Real.log_one, sub_zero] at h3
    exact h3
  rw [sub_zero] at hlim
  refine le_of_tendsto hlim ?_
  have hlt : ∀ᶠ ρ in 𝓝[>] (1 : ℝ), ρ < R := nhdsWithin_le_nhds (Iio_mem_nhds hR)
  filter_upwards [self_mem_nhdsWithin, hlt] with ρ h1 h2
  exact key ρ h1 h2

lemma polar_apply (p : ℝ × ℝ) : Complex.polarCoord.symm p = (p.1 : ℂ) * ee p.2 := by
  rw [Complex.polarCoord_symm_apply]; simp [ee]

/-- logarithmic area of an annulus -/
lemma annulus_area {B : ℝ} (hB : 1 ≤ B) :
    ∫⁻ w in {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ ≤ B}, ENNReal.ofReal (1 / ‖w‖ ^ 2) =
      ENNReal.ofReal (Real.log B) * ENNReal.ofReal (2 * Real.pi) := by
  have hms : MeasurableSet {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ ≤ B} :=
    (measurableSet_lt measurable_const measurable_norm).inter (measurableSet_le measurable_norm measurable_const)
  rw [← lintegral_indicator hms, ← Complex.lintegral_comp_polarCoord_symm, polarCoord_target]
  have hsub : Set.Ioc 1 B ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi :=
    Set.prod_mono (fun x hx => lt_trans one_pos hx.1) le_rfl
  have hm2 : MeasurableSet (Set.Ioc 1 B ×ˢ Set.Ioo (-Real.pi) Real.pi) := measurableSet_Ioc.prod measurableSet_Ioo
  have h1 : ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi, ENNReal.ofReal p.1 •
      ({w : ℂ | 1 < ‖w‖ ∧ ‖w‖ ≤ B}.indicator (fun w => ENNReal.ofReal (1 / ‖w‖ ^ 2))) (Complex.polarCoord.symm p) =
      ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        (Set.Ioc 1 B ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator (fun p => ENNReal.ofReal (1 / p.1)) p := by
    refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) ?_
    intro p hp
    have hp0 : 0 < p.1 := hp.1
    have hn : ‖Complex.polarCoord.symm p‖ = p.1 := by rw [polar_apply, norm_ray hp0.le]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, hn, Set.mem_prod, Set.mem_Ioc, hp.2, and_true]
    split_ifs with h
    · rw [smul_eq_mul, ← ENNReal.ofReal_mul hp0.le]
      congr 1
      field_simp
    · simp
  rw [h1, lintegral_indicator hm2, Measure.restrict_restrict hm2, Set.inter_eq_self_of_subset_left hsub,
    Measure.volume_eq_prod, setLIntegral_prod]
  · simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioo]
    rw [lintegral_mul_const _ (by fun_prop)]
    congr 1
    · rw [← ofReal_integral_eq_lintegral_ofReal]
      · rw [← intervalIntegral.integral_of_le hB, integral_one_div_of_pos one_pos (by linarith), div_one]
      · change IntegrableOn (fun x : ℝ => 1 / x) (Set.Ioc 1 B) volume
        rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hB]
        refine intervalIntegral.intervalIntegrable_one_div (fun x hx => ?_) continuousOn_id
        rw [Set.uIcc_of_le hB] at hx
        exact (lt_of_lt_of_le one_pos hx.1).ne'
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        have : 0 < x := lt_trans one_pos hx.1
        simp only [Pi.zero_apply]; positivity
    · congr 1; ring
  · exact (by fun_prop : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (1 / p.1))).aemeasurable

/-- the length-area principle -/
lemma length_area {F : ℂ → ℂ} {A M : ℝ} (hF : DifferentiableOn ℂ F DD) (hinj : Set.InjOn F DD)
    (hF1 : ∀ z ∈ DD, 1 < ‖F z‖) (hA : 0 < A) (hM : 0 ≤ M)
    (hbd : ∀ z ∈ DD, ‖F z - A * z‖ ≤ M)
    (hb : ∀ y ∈ Set.Ioo (-Real.pi) Real.pi, y ≠ 0 →
      Tendsto (fun r : ℝ => ‖F (r * ee y)‖) (𝓝[>] 1) (𝓝 1)) : A ≤ 1 := by
  have hpi := Real.pi_pos
  have main : ∀ R : ℝ, 1 < R → M + 1 < A * R → (A * R - M) ^ 2 ≤ R * (A * R + M) := by
    intro R hR hAR
    set B := A * R + M with hB
    have hB1 : 1 ≤ B := by linarith
    set S : Set ℂ := DD ∩ {z | ‖z‖ ≤ R} with hS
    have hSm : MeasurableSet S := isOpen_DD.measurableSet.inter (measurableSet_le measurable_norm measurable_const)
    set G : ℂ → ℝ := fun z => ‖deriv F z‖ ^ 2 / ‖F z‖ ^ 2 with hG
    have hGc : ContinuousOn G DD := by
      refine (((hF.deriv isOpen_DD).continuousOn.norm).pow 2).div ((hF.continuousOn.norm).pow 2) ?_
      intro z hz
      have := hF1 z hz
      positivity
    -- upper bound
    have hup : ∫⁻ z in S, ENNReal.ofReal (G z) ≤ ENNReal.ofReal (Real.log B) * ENNReal.ofReal (2 * Real.pi) := by
      have hder : ∀ z ∈ S, HasFDerivWithinAt F
          ((ContinuousLinearMap.toSpanSingleton ℂ (deriv F z)).restrictScalars ℝ : ℂ →L[ℝ] ℂ) S z := by
        intro z hz
        have h1 : HasDerivAt F (deriv F z) z :=
          ((hF z hz.1).differentiableAt (isOpen_DD.mem_nhds hz.1)).hasDerivAt
        exact (h1.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
      have h1 := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hSm hder
        (hinj.mono Set.inter_subset_left) (fun w => ENNReal.ofReal (1 / ‖w‖ ^ 2))
      have h2 : ∫⁻ z in S, ENNReal.ofReal (G z) = ∫⁻ w in F '' S, ENNReal.ofReal (1 / ‖w‖ ^ 2) := by
        rw [h1]
        refine setLIntegral_congr_fun hSm ?_
        intro z hz
        simp only
        rw [det_mul_complex, abs_of_nonneg (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        simp only [hG]
        ring
      rw [h2, ← annulus_area hB1]
      refine lintegral_mono_set ?_
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨hF1 z hz.1, ?_⟩
      have h3 := hbd z hz.1
      have h4 : ‖F z‖ ≤ ‖F z - A * z‖ + ‖(A : ℂ) * z‖ := by
        have := norm_add_le (F z - A * z) ((A : ℂ) * z)
        simpa using this
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA] at h4
      have h5 : ‖z‖ ≤ R := hz.2
      have h6 : A * ‖z‖ ≤ A * R := mul_le_mul_of_nonneg_left h5 hA.le
      linarith
    -- lower bound
    have hlow : ENNReal.ofReal (2 * Real.log (A * R - M) - Real.log R) * ENNReal.ofReal (2 * Real.pi) ≤
        ∫⁻ z in S, ENNReal.ofReal (G z) := by
      classical
      set H : ℂ → ℝ≥0∞ := S.indicator (fun z => ENNReal.ofReal (G z)) with hH
      have hHm : Measurable H := by
        have h1 : Measurable (DD.piecewise (fun z => ENNReal.ofReal (G z)) (fun _ => 0)) :=
          ContinuousOn.measurable_piecewise (ENNReal.continuous_ofReal.comp_continuousOn hGc)
            continuousOn_const isOpen_DD.measurableSet
        have h2 : H = {z : ℂ | ‖z‖ ≤ R}.indicator (DD.piecewise (fun z => ENNReal.ofReal (G z)) (fun _ => 0)) := by
          ext z
          simp only [hH, hS, Set.indicator_apply, Set.piecewise, Set.mem_inter_iff]
          by_cases ha : z ∈ DD <;> by_cases hb : z ∈ {z : ℂ | ‖z‖ ≤ R} <;> simp [ha, hb]
        rw [h2]
        exact h1.indicator (measurableSet_le measurable_norm measurable_const)
      rw [← lintegral_indicator hSm, ← Complex.lintegral_comp_polarCoord_symm, polarCoord_target]
      have hsub : Set.Ioc 1 R ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi :=
        Set.prod_mono (fun x hx => lt_trans one_pos hx.1) le_rfl
      refine le_trans ?_ (lintegral_mono_set hsub)
      have hmeas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 • H (Complex.polarCoord.symm p)) := by
        have : Measurable (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
          simp_rw [Complex.polarCoord_symm_apply]
          fun_prop
        exact (by fun_prop : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1)).mul (hHm.comp this)
      rw [Measure.volume_eq_prod, setLIntegral_prod_symm _ hmeas.aemeasurable]
      have hconst : ENNReal.ofReal (2 * Real.log (A * R - M) - Real.log R) * ENNReal.ofReal (2 * Real.pi) =
          ∫⁻ _ in Set.Ioo (-Real.pi) Real.pi, ENNReal.ofReal (2 * Real.log (A * R - M) - Real.log R) := by
        rw [setLIntegral_const, Real.volume_Ioo]
        congr 2; ring
      rw [hconst]
      refine lintegral_mono_ae ?_
      have hne : ∀ᵐ y : ℝ ∂(volume.restrict (Set.Ioo (-Real.pi) Real.pi)), y ≠ 0 :=
        ae_restrict_of_ae (by simp [ae_iff])
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hne] with y hy hy0
      have hmemR := ray_mem hR hy hy0
      have h1 := ray_length hF hF1 hy hy0 (hb y hy hy0) hR
      have h2 : 2 * Real.log (A * R - M) - Real.log R ≤ Real.log (‖F (R * ee y)‖ ^ 2) - Real.log R := by
        rw [Real.log_pow]
        have h3 := hbd _ hmemR
        have h4 : ‖(A : ℂ) * ((R : ℂ) * ee y)‖ ≤ ‖F (R * ee y)‖ + ‖F (R * ee y) - A * ((R : ℂ) * ee y)‖ := by
          have := norm_sub_le (F (R * ee y)) (F (R * ee y) - A * ((R : ℂ) * ee y))
          simpa using this
        rw [norm_mul, norm_ray (by linarith), Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA] at h4
        have h5 : Real.log (A * R - M) ≤ Real.log ‖F (R * ee y)‖ :=
          Real.log_le_log (by linarith) (by linarith)
        push_cast
        linarith
      refine (ENNReal.ofReal_le_ofReal h2).trans (h1.trans ?_)
      refine le_of_eq (setLIntegral_congr_fun measurableSet_Ioc ?_)
      intro r hr
      have hr1 : 1 < r := hr.1
      have hmem : (r : ℂ) * ee y ∈ S := by
        refine ⟨ray_mem hr1 hy hy0, ?_⟩
        show ‖(r : ℂ) * ee y‖ ≤ R
        rw [norm_ray (by linarith)]; exact hr.2
      simp only [polar_apply, hH, Set.indicator_of_mem hmem, smul_eq_mul, hG]
      rw [← ENNReal.ofReal_mul (by linarith)]
    have h1 := hlow.trans hup
    have h2 := (ENNReal.mul_le_mul_iff_left (by simp [hpi]) ENNReal.ofReal_ne_top).mp h1
    have h3 := (ENNReal.ofReal_le_ofReal_iff (Real.log_nonneg hB1)).mp h2
    have hx : 0 < A * R - M := by linarith
    have h4 : Real.log ((A * R - M) ^ 2) ≤ Real.log (R * B) := by
      rw [Real.log_pow, Real.log_mul (by linarith) (by linarith)]
      push_cast; linarith
    exact (Real.log_le_log_iff (by positivity) (by nlinarith)).mp h4
  by_contra hcon
  have hA1 : 1 < A := not_le.mp hcon
  have hq : 0 < A ^ 2 - A := by nlinarith
  set R := (2 * A + 1) * M / (A ^ 2 - A) + M + 2 with hR
  have hpos : 0 ≤ (2 * A + 1) * M / (A ^ 2 - A) := by positivity
  have h1 := main R (by linarith) (by nlinarith)
  have h2 : (A ^ 2 - A) * R = (2 * A + 1) * M + (A ^ 2 - A) * (M + 2) := by
    have h5 : (A ^ 2 - A) * ((2 * A + 1) * M / (A ^ 2 - A)) = (2 * A + 1) * M := mul_div_cancel₀ _ hq.ne'
    rw [hR]; linear_combination h5
  have hR0 : 0 < R := by linarith
  have h3 : (A ^ 2 - A) * R * R ≤ (2 * A + 1) * M * R := by nlinarith
  have h4 := le_of_mul_le_mul_right h3 hR0
  nlinarith

/-- the particle map minus its linear part is bounded on the whole exterior disc -/
lemma attach_bounded {P : Set ℂ} {c : ℝ} {f : ℂ → ℂ} (hf : IsAttachingMap P c f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, 1 < ‖z‖ → ‖f z - (Real.exp c : ℂ) * z‖ ≤ M := by
  obtain ⟨C, hC⟩ := hf.isBigO.bound
  rw [← comap_norm_atTop, eventually_comap] at hC
  obtain ⟨R, hR⟩ := eventually_atTop.mp hC
  have hK : IsCompact ({z : ℂ | 1 ≤ ‖z‖} ∩ Metric.closedBall 0 R) :=
    (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const continuous_norm)
  have hc : ContinuousOn (fun z : ℂ => f z - (Real.exp c : ℂ) * z) ({z : ℂ | 1 ≤ ‖z‖} ∩ Metric.closedBall 0 R) :=
    (hf.continuousOn.mono Set.inter_subset_left).sub (by fun_prop)
  obtain ⟨C', hC'⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨max 0 (max C C'), le_max_left _ _, fun z hz => ?_⟩
  by_cases h : R ≤ ‖z‖
  · have := hR ‖z‖ h z rfl
    rw [norm_one, mul_one] at this
    exact this.trans ((le_max_left _ _).trans (le_max_right _ _))
  · have := hC' z ⟨hz.le, by rw [mem_closedBall_zero_iff]; exact (not_le.mp h).le⟩
    exact this.trans ((le_max_right _ _).trans (le_max_right _ _))

lemma key {P : Set ℂ} {c β : ℝ} {f : ℂ → ℂ} (hf : IsAttachingMap P c f) (hβ : IsBaseAngle P f β) :
    Real.exp c * Real.cos (β / 2) ^ 2 ≤ 1 := by
  have hpi := Real.pi_pos
  have hcos : 0 < Real.cos (β / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hβ.pos], by linarith [hβ.lt_pi]⟩
  set a := Real.cos (β / 2) ^ 2 with ha
  have ha0 : 0 < a := by positivity
  have hcosβ : 2 * a = 1 + Real.cos β := by
    have := Real.cos_sq (β / 2)
    rw [show 2 * (β / 2) = β by ring] at this
    rw [ha, this]; ring
  set V : ℂ → ℂ := fun z => (a : ℂ) * (J z + 2) - 2 with hV
  have hVim : ∀ z ∈ DD, (V z).im ≠ 0 := by
    intro z hz
    have h1 : (V z).im = a * (J z).im := by simp [hV]
    rw [h1]
    exact mul_ne_zero ha0.ne' (J_im_ne hz.1 hz.2)
  have hex : ∀ z ∈ DD, ∃ w : ℂ, 1 < ‖w‖ ∧ J w = V z := by
    intro z hz
    apply J_surj
    intro x _ hx
    apply hVim z hz
    rw [hx]; simp
  set t : ℂ → ℂ := fun z => Jinv (V z) with ht
  have ht1 : ∀ z ∈ DD, 1 < ‖t z‖ := fun z hz => (Jinv_spec (hex z hz)).1
  have htJ : ∀ z ∈ DD, J (t z) = V z := fun z hz => (Jinv_spec (hex z hz)).2
  have htd : DifferentiableOn ℂ t DD := by
    intro z hz
    have h1 : DifferentiableAt ℂ V z :=
      ((((J_strict hz.1).1.hasDerivAt.differentiableAt).add_const 2).const_mul (a : ℂ)).sub_const 2
    exact ((Jinv_diff (hex z hz)).comp z h1).differentiableWithinAt
  have hti : Set.InjOn t DD := by
    intro z hz w hw h
    have h1 : V z = V w := by rw [← htJ z hz, ← htJ w hw, h]
    have h2 : J z = J w := by
      have h3 : (a : ℂ) * (J z - J w) = 0 := by simp only [hV] at h1; linear_combination h1
      rcases mul_eq_zero.mp h3 with h4 | h4
      · exact absurd (Complex.ofReal_eq_zero.mp h4) ha0.ne'
      · exact sub_eq_zero.mp h4
    exact J_inj hz.1 hw.1 h2
  have htb : ∀ z ∈ DD, ‖t z - a * z‖ ≤ 3 * a + 3 := by
    intro z hz
    have h1 := htJ z hz
    have h2 : t z - a * z = a * z⁻¹ + 2 * a - 2 - (t z)⁻¹ := by
      simp only [hV, J] at h1; linear_combination h1
    have h3 : ‖z⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hz.1.le
    have h4 : ‖(t z)⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ (ht1 z hz).le
    rw [h2]
    calc ‖(a : ℂ) * z⁻¹ + 2 * a - 2 - (t z)⁻¹‖ ≤ ‖(a : ℂ) * z⁻¹‖ + ‖(2 * a : ℂ)‖ + ‖(2 : ℂ)‖ + ‖(t z)⁻¹‖ := by
          refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
      _ ≤ a * 1 + 2 * a + 2 + 1 := by
          have e1 : ‖(a : ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
          rw [norm_mul, norm_mul, e1]
          simp only [Complex.norm_ofNat]
          nlinarith
      _ = 3 * a + 3 := by ring
  obtain ⟨M1, hM1, hfb⟩ := attach_bounded hf
  have hexp := Real.exp_pos c
  refine length_area (F := fun z => f (t z)) (M := M1 + Real.exp c * (3 * a + 3)) ?_ ?_ ?_ (by positivity) (by positivity) ?_ ?_
  · intro z hz
    have h1 : DifferentiableAt ℂ f (t z) :=
      (hf.differentiableOn (t z) (ht1 z hz)).differentiableAt (isOpen_ext.mem_nhds (ht1 z hz))
    exact (h1.comp z ((htd z hz).differentiableAt (isOpen_DD.mem_nhds hz))).differentiableWithinAt
  · intro z hz w hw h
    exact hti hz hw (hf.bijOn.injOn (ht1 z hz) (ht1 w hw) h)
  · intro z hz
    exact (hf.bijOn.mapsTo (ht1 z hz)).1
  · intro z hz
    have h1 := hfb (t z) (ht1 z hz)
    have h2 : ‖(Real.exp c : ℂ) * (t z - a * z)‖ ≤ Real.exp c * (3 * a + 3) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hexp]
      exact mul_le_mul_of_nonneg_left (htb z hz) hexp.le
    have h3 : f (t z) - ((Real.exp c * a : ℝ) : ℂ) * z =
        (f (t z) - (Real.exp c : ℂ) * t z) + (Real.exp c : ℂ) * (t z - a * z) := by push_cast; ring
    rw [h3]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  · intro y hy hy0
    rw [tendsto_iff_ultrafilter]
    intro U hU
    have hmem : ∀ᶠ r : ℝ in (U : Filter ℝ), (r : ℂ) * ee y ∈ DD ∧ 1 < r ∧ r < 2 := by
      have h1 : ∀ᶠ r : ℝ in 𝓝[>] (1 : ℝ), (r : ℂ) * ee y ∈ DD := by
        filter_upwards [self_mem_nhdsWithin] with r hr
        exact ray_mem (show (1 : ℝ) < r from hr) hy hy0
      have h3 : ∀ᶠ r : ℝ in 𝓝[>] (1 : ℝ), 1 < r := self_mem_nhdsWithin
      have h2 : ∀ᶠ r : ℝ in 𝓝[>] (1 : ℝ), r < 2 := nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
      exact hU (h1.and (h3.and h2))
    have hK : IsCompact ({z : ℂ | 1 ≤ ‖z‖} ∩ Metric.closedBall 0 (5 * a + 3)) :=
      (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const continuous_norm)
    have hUK : ((U.map fun r : ℝ => t ((r : ℂ) * ee y)) : Filter ℂ) ≤
        𝓟 ({z : ℂ | 1 ≤ ‖z‖} ∩ Metric.closedBall 0 (5 * a + 3)) := by
      rw [le_principal_iff]
      show ∀ᶠ r : ℝ in (U : Filter ℝ), t ((r : ℂ) * ee y) ∈ _
      filter_upwards [hmem] with r hr
      refine ⟨(ht1 _ hr.1).le, ?_⟩
      rw [mem_closedBall_zero_iff]
      have h1 := htb _ hr.1
      have h2 : ‖t ((r : ℂ) * ee y)‖ ≤ ‖t ((r : ℂ) * ee y) - a * ((r : ℂ) * ee y)‖ + ‖(a : ℂ) * ((r : ℂ) * ee y)‖ := by
        have := norm_add_le (t ((r : ℂ) * ee y) - a * ((r : ℂ) * ee y)) ((a : ℂ) * ((r : ℂ) * ee y))
        simpa using this
      have h4 : ‖(r : ℂ) * ee y‖ ≤ 2 := by
        rw [norm_ray (by linarith [hr.2.1])]; exact hr.2.2.le
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0] at h2
      nlinarith
    obtain ⟨x, hxK, hx⟩ := hK.ultrafilter_le_nhds _ hUK
    have hx1 : 1 ≤ ‖x‖ := hxK.1
    have hx0 : x ≠ 0 := by rintro rfl; simp at hx1; linarith
    have htend : Tendsto (fun r : ℝ => t ((r : ℂ) * ee y)) U (𝓝 x) := hx
    have hJc : ∀ w : ℂ, w ≠ 0 → ContinuousAt J w := fun w hw =>
      continuousAt_id.add (continuousAt_inv₀ hw)
    have hee0 : ee y ≠ 0 := by
      intro h; have := norm_ee y; rw [h] at this; simp at this
    have hlim1 : Tendsto (fun r : ℝ => J (t ((r : ℂ) * ee y))) U (𝓝 (J x)) := (hJc x hx0).tendsto.comp htend
    have hr1 : Tendsto (fun r : ℝ => (r : ℂ) * ee y) U (𝓝 (ee y)) :=
      ((tendsto_nhdsWithin_iff.mp (ray_tendsto (norm_ee y).ge)).1).mono_left hU
    have hlim2 : Tendsto (fun r : ℝ => V ((r : ℂ) * ee y)) U (𝓝 (V (ee y))) :=
      ((((hJc _ hee0).tendsto.comp hr1).add_const 2).const_mul (a : ℂ)).sub_const 2
    have hJx : J x = V (ee y) := by
      refine tendsto_nhds_unique (hlim1.congr' ?_) hlim2
      filter_upwards [hmem] with r hr
      exact htJ _ hr.1
    have hVy : V (ee y) = ((a * (2 * Real.cos y + 2) - 2 : ℝ) : ℂ) := by
      simp only [hV]
      rw [J_of_norm_one (norm_ee y), ee_re]; push_cast; ring
    have ha1 : a ≤ 1 := by rw [ha]; exact Real.cos_sq_le_one _
    have hxn : ‖x‖ = 1 := by
      refine J_real hx0 ?_ (hJx.trans hVy)
      have h1 := Real.neg_one_le_cos y
      have h2 := Real.cos_le_one y
      rw [abs_le]; constructor <;> nlinarith
    have hxre : 2 * x.re = a * (2 * Real.cos y + 2) - 2 := by
      have := (J_of_norm_one hxn).symm.trans (hJx.trans hVy)
      exact_mod_cast this
    have hcosy : Real.cos y < 1 := by
      rw [← Real.cos_zero, ← Real.cos_abs y]
      refine Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (abs_le.mpr ⟨hy.1.le, hy.2.le⟩) (abs_pos.mpr hy0)
    have hxarg : Complex.exp ((x.arg : ℂ) * Complex.I) = x := by
      have := Complex.norm_mul_exp_arg_mul_I x
      rw [hxn] at this; simpa using this
    have hxcos : x.re = Real.cos x.arg := by
      rw [Complex.cos_arg hx0, hxn, div_one]
    have hlt : Real.cos x.arg < Real.cos β := by rw [← hxcos]; nlinarith
    have hnot : ¬ |x.arg| ≤ β := by
      intro h
      have := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hβ.lt_pi.le h
      rw [Real.cos_abs] at this
      linarith
    have hfx : f x ∉ closure P := by
      have := hβ.preimage x.arg (Complex.neg_pi_lt_arg x).le (Complex.arg_le_pi x)
      rw [hxarg] at this
      exact fun h => hnot (this.mp h)
    have h1 := boundary_norm hf hxn hfx
    have h2 : Tendsto (fun r : ℝ => t ((r : ℂ) * ee y)) U (𝓝[{z : ℂ | 1 ≤ ‖z‖}] x) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨htend, ?_⟩
      filter_upwards [hmem] with r hr
      exact (ht1 _ hr.1).le
    have h3 := ((hf.continuousOn x hx1).tendsto.comp h2).norm
    rw [h1] at h3
    exact h3

/-- the base angle of the slit of capacity `c` -/
noncomputable def bQ (c : ℝ) : ℝ := 2 * Real.arctan (Real.sqrt (Real.exp c - 1))

lemma bQ_pos {c : ℝ} (hc : 0 < c) : 0 < bQ c := by
  have h1 : 0 < Real.exp c - 1 := by linarith [Real.add_one_lt_exp hc.ne']
  have := Real.arctan_pos.mpr (Real.sqrt_pos.mpr h1)
  unfold bQ; linarith

lemma bQ_lt (c : ℝ) : bQ c < Real.pi := by
  have := Real.arctan_lt_pi_div_two (Real.sqrt (Real.exp c - 1))
  unfold bQ; linarith

lemma cos_bQ {c : ℝ} (hc : 0 < c) : Real.cos (bQ c) = 2 / Real.exp c - 1 := by
  have h1 : 0 < Real.exp c - 1 := by linarith [Real.add_one_lt_exp hc.ne']
  unfold bQ
  rw [Real.cos_two_mul, Real.cos_sq_arctan, Real.sq_sqrt h1.le]
  congr 1
  rw [show 1 + (Real.exp c - 1) = Real.exp c by ring]; ring

lemma bQ_lim : Tendsto (fun c : ℝ => bQ c ^ 2 / c) (𝓝[>] 0) (𝓝 4) := by
  have hpos : ∀ᶠ c : ℝ in 𝓝[>] (0 : ℝ), 0 < c := self_mem_nhdsWithin
  have e1 : Tendsto (fun t : ℝ => t⁻¹ * (Real.exp t - 1)) (𝓝[>] 0) (𝓝 1) := by
    have := (Real.hasDerivAt_exp 0).tendsto_slope_zero_right
    simpa using this
  have e2 : Tendsto (fun t : ℝ => t⁻¹ * Real.arctan t) (𝓝[>] 0) (𝓝 1) := by
    have := (Real.hasDerivAt_arctan 0).tendsto_slope_zero_right
    simpa using this
  have e3 : Tendsto (fun c : ℝ => Real.sqrt (Real.exp c - 1)) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h : Continuous (fun c : ℝ => Real.sqrt (Real.exp c - 1)) := by fun_prop
      have h2 := h.tendsto 0
      simp only [Real.exp_zero, sub_self, Real.sqrt_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    · filter_upwards [hpos] with c hc
      exact Real.sqrt_pos.mpr (by linarith [Real.add_one_lt_exp hc.ne'])
  have e4 := (((e2.comp e3).pow 2).mul e1).const_mul 4
  rw [show (4 : ℝ) * (1 ^ 2 * 1) = 4 by norm_num] at e4
  refine e4.congr' ?_
  filter_upwards [hpos] with c hc
  have h1 : 0 < Real.exp c - 1 := by linarith [Real.add_one_lt_exp hc.ne']
  have h2 := Real.sq_sqrt h1.le
  have h3 := Real.sqrt_pos.mpr h1
  simp only [Function.comp, bQ]
  set s := Real.sqrt (Real.exp c - 1)
  rw [← h2]
  field_simp
  ring

/-- the square root factor -/
noncomputable def rr (e₁ e₂ ζ : ℂ) : ℂ :=
  (1 - e₁ * ζ) ^ (((2 : ℕ) : ℂ)⁻¹) * (1 - e₂ * ζ) ^ (((2 : ℕ) : ℂ)⁻¹)

lemma re_half : 0 < (((2 : ℕ) : ℂ)⁻¹).re := by
  simp

lemma re_factor {e ζ : ℂ} (he : ‖e‖ = 1) : 1 - ‖ζ‖ ≤ (1 - e * ζ).re := by
  have h1 := Complex.re_le_norm (e * ζ)
  rw [norm_mul, he, one_mul] at h1
  simp only [Complex.sub_re, Complex.one_re]
  linarith

lemma rr_cont {e₁ e₂ : ℂ} (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    ContinuousAt (rr e₁ e₂) ζ := by
  have h : ∀ e : ℂ, ‖e‖ = 1 → ContinuousAt (fun ζ : ℂ => (1 - e * ζ) ^ (((2 : ℕ) : ℂ)⁻¹)) ζ := by
    intro e he
    have h3 : ContinuousAt (fun x : ℂ => x ^ (((2 : ℕ) : ℂ)⁻¹)) (1 - e * ζ) :=
      Complex.continuousAt_cpow_const_of_re_pos (Or.inl (by linarith [re_factor (ζ := ζ) he])) re_half
    exact ContinuousAt.comp (f := fun ζ : ℂ => 1 - e * ζ) h3 (by fun_prop)
  exact (h e₁ h1).mul (h e₂ h2)

lemma rr_diff {e₁ e₂ : ℂ} (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    DifferentiableAt ℂ (rr e₁ e₂) ζ := by
  have h : ∀ e : ℂ, ‖e‖ = 1 → DifferentiableAt ℂ (fun ζ : ℂ => (1 - e * ζ) ^ (((2 : ℕ) : ℂ)⁻¹)) ζ := by
    intro e he
    have h3 : 1 - e * ζ ∈ Complex.slitPlane := Or.inl (by linarith [re_factor (ζ := ζ) he])
    exact DifferentiableAt.cpow_const (by fun_prop) h3
  exact (h e₁ h1).mul (h e₂ h2)

lemma rr_sq (e₁ e₂ ζ : ℂ) : rr e₁ e₂ ζ ^ 2 = (1 - e₁ * ζ) * (1 - e₂ * ζ) := by
  unfold rr
  rw [mul_pow, Complex.cpow_nat_inv_pow _ two_ne_zero, Complex.cpow_nat_inv_pow _ two_ne_zero]

/-- the explicit slit map -/
noncomputable def sf (c : ℝ) (z : ℂ) : ℂ :=
  (Real.exp c : ℂ) / 4 * z * (1 + z⁻¹ + rr (Complex.exp ((bQ c : ℂ) * Complex.I))
    (Complex.exp (((-bQ c : ℝ) : ℂ) * Complex.I)) z⁻¹) ^ 2

noncomputable def sg (c : ℝ) (z : ℂ) : ℂ :=
  (Real.exp c : ℂ) / 4 * z * (1 + z⁻¹ - rr (Complex.exp ((bQ c : ℂ) * Complex.I))
    (Complex.exp (((-bQ c : ℝ) : ℂ) * Complex.I)) z⁻¹) ^ 2

lemma e_mul (c : ℝ) : Complex.exp ((bQ c : ℂ) * Complex.I) * Complex.exp (((-bQ c : ℝ) : ℂ) * Complex.I) = 1 := by
  rw [← Complex.exp_add]; push_cast [-Complex.ofReal_exp]; rw [show (bQ c : ℂ) * Complex.I + -(bQ c : ℂ) * Complex.I = 0 by ring, Complex.exp_zero]

lemma e_add {c : ℝ} (hc : 0 < c) : Complex.exp ((bQ c : ℂ) * Complex.I) + Complex.exp (((-bQ c : ℝ) : ℂ) * Complex.I) =
    4 / (Real.exp c : ℂ) - 2 := by
  have h1 : Complex.exp ((bQ c : ℂ) * Complex.I) + Complex.exp (((-bQ c : ℝ) : ℂ) * Complex.I) = 2 * Complex.cos (bQ c) := by
    rw [Complex.cos]; push_cast [-Complex.ofReal_exp]; ring
  rw [h1, ← Complex.ofReal_cos, cos_bQ hc]; push_cast [-Complex.ofReal_exp]; ring

lemma r_sq {c : ℝ} (hc : 0 < c) (z : ℂ) : rr (Complex.exp ((bQ c : ℂ) * Complex.I))
    (Complex.exp (((-bQ c : ℝ) : ℂ) * Complex.I)) z⁻¹ ^ 2 = (1 + z⁻¹) ^ 2 - 4 * z⁻¹ / (Real.exp c : ℂ) := by
  rw [rr_sq]
  linear_combination (-z⁻¹) * e_add hc + z⁻¹ ^ 2 * e_mul c

lemma sf_sg {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : z ≠ 0) : sf c z * sg c z = 1 := by
  have h1 := r_sq hc z
  have he : (Real.exp c : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos c).ne'
  unfold sf sg
  set r := rr (Complex.exp ((bQ c : ℂ) * Complex.I)) (Complex.exp (((-bQ c : ℝ) : ℂ) * Complex.I)) z⁻¹
  have h2 : (1 + z⁻¹ + r) * (1 + z⁻¹ - r) = 4 * z⁻¹ / (Real.exp c : ℂ) := by linear_combination -h1
  calc _ = ((Real.exp c : ℂ) / 4 * z) ^ 2 * ((1 + z⁻¹ + r) * (1 + z⁻¹ - r)) ^ 2 := by ring
    _ = 1 := by rw [h2]; field_simp

lemma J_sf {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : z ≠ 0) :
    J (sf c z) = (Real.exp c : ℂ) * (J z + 2) - 2 := by
  have h1 := r_sq hc z
  have he : (Real.exp c : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos c).ne'
  have h2 : (sf c z)⁻¹ = sg c z := inv_eq_of_mul_eq_one_right (sf_sg hc hz)
  unfold J
  rw [h2]
  unfold sf sg
  set r := rr (Complex.exp ((bQ c : ℂ) * Complex.I)) (Complex.exp (((-bQ c : ℝ) : ℂ) * Complex.I)) z⁻¹
  calc _ = (Real.exp c : ℂ) / 2 * z * ((1 + z⁻¹) ^ 2 + r ^ 2) := by ring
    _ = _ := by rw [h1]; field_simp; ring

/-- if the slit map has a value on the circle then the argument is on the circle -/
lemma circle_of {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : z ≠ 0) {x : ℝ} (hx1 : -2 ≤ x) (hx2 : x ≤ 4 * Real.exp c - 2)
    (h : J (sf c z) = (x : ℂ)) : ‖z‖ = 1 := by
  have hE : 0 < Real.exp c := Real.exp_pos c
  have he : (Real.exp c : ℂ) ≠ 0 := by exact_mod_cast hE.ne'
  have h1 : J z = (((x + 2) / Real.exp c - 2 : ℝ) : ℂ) := by
    rw [J_sf hc hz] at h
    push_cast [-Complex.ofReal_exp]
    field_simp
    linear_combination h
  refine J_real hz ?_ h1
  have h2 : 0 ≤ (x + 2) / Real.exp c := div_nonneg (by linarith) hE.le
  have h3 : (x + 2) / Real.exp c ≤ 4 := by rw [div_le_iff₀ hE]; linarith
  rw [abs_le]; constructor <;> linarith

lemma sf_norm {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : 1 < ‖z‖) : 1 < ‖sf c z‖ := by
  have hE1 : 1 < Real.exp c := by linarith [Real.add_one_lt_exp hc.ne']
  set e₁ := Complex.exp ((bQ c : ℂ) * Complex.I) with he₁
  set e₂ := Complex.exp (((-bQ c : ℝ) : ℂ) * Complex.I) with he₂
  have hn1 : ‖e₁‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hn2 : ‖e₂‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  set h : ℂ → ℝ := fun ζ => ((1 + ζ) * conj (rr e₁ e₂ ζ)).re with hh
  have hcont : ContinuousOn h (Metric.ball 0 1) := by
    intro ζ hζ
    have h1 := rr_cont hn1 hn2 (mem_ball_zero_iff.mp hζ).le
    have h2 : ContinuousAt (fun ζ => conj (rr e₁ e₂ ζ)) ζ := Complex.continuous_conj.continuousAt.comp h1
    exact (Complex.continuous_re.continuousAt.comp ((by fun_prop : ContinuousAt (fun ζ : ℂ => 1 + ζ) ζ).mul h2)).continuousWithinAt
  have h0 : h 0 = 1 := by simp [hh, rr]
  have hid : ∀ w : ℂ, ‖1 + w + rr e₁ e₂ w‖ ^ 2 - ‖1 + w - rr e₁ e₂ w‖ ^ 2 = 4 * h w := by
    intro w
    simp only [hh, ← Complex.normSq_eq_norm_sq]
    rw [Complex.normSq_add (1 + w), Complex.normSq_sub (1 + w)]; ring
  have hsfn : ∀ w : ℂ, w ≠ 0 → ‖sf c w‖ = Real.exp c / 4 * ‖w‖ * ‖1 + w⁻¹ + rr e₁ e₂ w⁻¹‖ ^ 2 := by
    intro w _
    unfold sf
    rw [← he₁, ← he₂, norm_mul, norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos c)]
    simp
  have hsgn : ∀ w : ℂ, w ≠ 0 → ‖sg c w‖ = Real.exp c / 4 * ‖w‖ * ‖1 + w⁻¹ - rr e₁ e₂ w⁻¹‖ ^ 2 := by
    intro w _
    unfold sg
    rw [← he₁, ← he₂, norm_mul, norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos c)]
    simp
  have hprod : ∀ w : ℂ, w ≠ 0 → ‖sf c w‖ * ‖sg c w‖ = 1 := by
    intro w hw
    rw [← norm_mul, sf_sg hc hw]; simp
  have hnz : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, h ζ ≠ 0 := by
    intro ζ hζ hz0
    by_cases hζ0 : ζ = 0
    · rw [hζ0, h0] at hz0; exact one_ne_zero hz0
    have hw : ζ⁻¹ ≠ 0 := inv_ne_zero hζ0
    have h1 := hid ζ
    rw [hz0] at h1
    have h2 : ‖sf c ζ⁻¹‖ = ‖sg c ζ⁻¹‖ := by
      rw [hsfn _ hw, hsgn _ hw, inv_inv]
      congr 1; linarith
    have h3 := hprod _ hw
    rw [← h2] at h3
    have h4 : ‖sf c ζ⁻¹‖ = 1 := by nlinarith [norm_nonneg (sf c ζ⁻¹)]
    have h5 := J_of_norm_one h4
    have h6 := abs_le.mp (abs_two_re h4)
    have h7 := circle_of hc hw h6.1 (by linarith [h6.2]) h5
    rw [norm_inv, inv_eq_one] at h7
    rw [mem_ball_zero_iff] at hζ
    linarith
  have hpos : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, 0 < h ζ := by
    intro ζ hζ
    by_contra hcon
    have h1 := (convex_ball (0 : ℂ) 1).isPreconnected.intermediate_value hζ (Metric.mem_ball_self one_pos) hcont
    obtain ⟨w, hw, hw0⟩ := h1 (show (0 : ℝ) ∈ Set.Icc (h ζ) (h 0) from ⟨not_lt.mp hcon, by rw [h0]; exact zero_le_one⟩)
    exact hnz w hw hw0
  have hz0 := ne_zero_of_ext hz
  have hzb : z⁻¹ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_inv]; exact inv_lt_one_of_one_lt₀ hz
  have h1 := hpos _ hzb
  have h2 := hid z⁻¹
  have h3 : ‖sg c z‖ < ‖sf c z‖ := by
    rw [hsfn z hz0, hsgn z hz0]
    have : 0 < Real.exp c / 4 * ‖z‖ := by positivity
    exact mul_lt_mul_of_pos_left (by linarith) this
  have h4 := hprod z hz0
  nlinarith [norm_nonneg (sg c z), norm_nonneg (sf c z)]

lemma sf_contAt {c : ℝ} {z : ℂ} (hz : 1 ≤ ‖z‖) : ContinuousAt (sf c) z := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz; linarith
  have hi : ContinuousAt (fun z : ℂ => z⁻¹) z := continuousAt_inv₀ hz0
  have h1 : ContinuousAt (fun z : ℂ => rr (Complex.exp ((bQ c : ℂ) * Complex.I))
      (Complex.exp (((-bQ c : ℝ) : ℂ) * Complex.I)) z⁻¹) z :=
    ContinuousAt.comp (f := fun z : ℂ => z⁻¹) (rr_cont (Complex.norm_exp_ofReal_mul_I _) (Complex.norm_exp_ofReal_mul_I _)
      (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hz)) hi
  exact (continuousAt_const.mul continuousAt_id).mul (((continuousAt_const.add hi).add h1).pow 2)

lemma sf_diffAt {c : ℝ} {z : ℂ} (hz : 1 < ‖z‖) : DifferentiableAt ℂ (sf c) z := by
  have hz0 := ne_zero_of_ext hz
  have hi : DifferentiableAt ℂ (fun z : ℂ => z⁻¹) z := differentiableAt_inv hz0
  have h1 : DifferentiableAt ℂ (fun z : ℂ => rr (Complex.exp ((bQ c : ℂ) * Complex.I))
      (Complex.exp (((-bQ c : ℝ) : ℂ) * Complex.I)) z⁻¹) z :=
    DifferentiableAt.comp (f := fun z : ℂ => z⁻¹) z (rr_diff (Complex.norm_exp_ofReal_mul_I _) (Complex.norm_exp_ofReal_mul_I _)
      (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz)) hi
  exact ((differentiableAt_const _).mul differentiableAt_id).mul ((((differentiableAt_const _).add hi).add h1).pow 2)

lemma slit_iff {c x : ℝ} (hc : 0 < c) (hx : 1 ≤ x) :
    x ≤ 1 + slitLength c ↔ x + x⁻¹ ≤ 4 * Real.exp c - 2 := by
  have hE1 : 1 < Real.exp c := by linarith [Real.add_one_lt_exp hc.ne']
  set a := Real.exp c with ha
  set S := Real.sqrt (a * (a - 1)) with hS
  have hS2 : S ^ 2 = a * (a - 1) := Real.sq_sqrt (by nlinarith)
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hS1 : a - 1 ≤ S := Real.le_sqrt_of_sq_le (by nlinarith)
  have hd : slitLength c = 2 * (a - 1) + 2 * S := rfl
  have hx0 : 0 < x := by linarith
  have h1 : x + x⁻¹ ≤ 4 * a - 2 ↔ (x - (2 * a - 1)) ^ 2 ≤ (2 * S) ^ 2 := by
    have h2 : x * (x + x⁻¹) = x ^ 2 + 1 := by field_simp
    constructor
    · intro h
      have := mul_le_mul_of_nonneg_left h hx0.le
      nlinarith
    · intro h
      refine le_of_mul_le_mul_left ?_ hx0
      nlinarith
  rw [h1, hd]
  constructor
  · intro h
    apply sq_le_sq'  <;> linarith
  · intro h
    have := abs_le_of_sq_le_sq h (by linarith)
    linarith [(abs_le.mp this).2]

lemma slitLength_pos {c : ℝ} (hc : 0 < c) : 0 < slitLength c := by
  have hE1 : 1 < Real.exp c := by linarith [Real.add_one_lt_exp hc.ne']
  have := Real.sqrt_nonneg (Real.exp c * (Real.exp c - 1))
  unfold slitLength; linarith

lemma J_ofReal (x : ℝ) : J (x : ℂ) = ((x + x⁻¹ : ℝ) : ℂ) := by unfold J; push_cast [-Complex.ofReal_exp]; ring

lemma two_le_add_inv {x : ℝ} (hx : 0 < x) : 2 ≤ x + x⁻¹ := by
  have : x + x⁻¹ - 2 = (x - 1) ^ 2 * x⁻¹ := by field_simp; ring
  have h2 : 0 ≤ (x - 1) ^ 2 * x⁻¹ := by positivity
  linarith

lemma closure_slit {d : ℝ} (hd : 0 < d) : closure (slit d) = (fun x : ℝ => (x : ℂ)) '' Set.Icc 1 (1 + d) := by
  unfold slit
  refine Set.Subset.antisymm ?_ ?_
  · refine closure_minimal (Set.image_mono Set.Ioc_subset_Icc_self) ?_
    exact (isCompact_Icc.image Complex.continuous_ofReal).isClosed
  · have h := image_closure_subset_closure_image (s := Set.Ioc 1 (1 + d)) Complex.continuous_ofReal
    rwa [closure_Ioc (by linarith)] at h

/-- a positive real value of `J` at least `2` is taken only at real points -/
lemma real_of_J {w : ℂ} (hw : 1 ≤ ‖w‖) {x : ℝ} (hx : 2 ≤ x) (h : J w = (x : ℂ)) : ∃ u : ℝ, 1 ≤ u ∧ w = (u : ℂ) := by
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw; linarith
  have hw1 : 1 ≤ ‖w‖ ^ 2 := by nlinarith
  have him := J_im w
  rw [h, Complex.ofReal_im] at him
  by_cases hi : w.im = 0
  · have hwr : w = (w.re : ℂ) := by apply Complex.ext <;> simp [hi]
    have h1 : J w = ((w.re + w.re⁻¹ : ℝ) : ℂ) := by rw [hwr, J_ofReal]; simp
    have h2 : w.re + w.re⁻¹ = x := by rw [h1] at h; exact_mod_cast h
    have h3 : 0 < w.re := by
      by_contra hcon
      have := inv_nonpos.mpr (not_lt.mp hcon)
      linarith [not_lt.mp hcon]
    refine ⟨w.re, ?_, hwr⟩
    rw [hwr, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h3] at hw
    exact hw
  · have h1 : 1 - (‖w‖ ^ 2)⁻¹ = 0 := by
      rcases mul_eq_zero.mp him.symm with h2 | h2
      · exact absurd h2 hi
      · exact h2
    have h2 : ‖w‖ ^ 2 = 1 := by
      have : (‖w‖ ^ 2)⁻¹ = 1 := by linarith
      simpa using this
    have h3 : ‖w‖ = 1 := by nlinarith
    have h4 := J_of_norm_one h3
    rw [h] at h4
    have h5 : x = 2 * w.re := by exact_mod_cast h4
    have h6 := (abs_le.mp (abs_two_re h3)).2
    have h7 : w.re = 1 := by linarith
    refine ⟨1, le_rfl, ?_⟩
    have h8 : Complex.normSq w = 1 := by rw [Complex.normSq_eq_norm_sq, h2]
    rw [Complex.normSq_apply, h7] at h8
    exact absurd (by nlinarith : w.im = 0) hi

lemma slit_particle {d : ℝ} (hd : 0 < d) : IsParticle (slit d) where
  subset_exterior := by
    rintro _ ⟨x, hx, rfl⟩
    show 1 < ‖(x : ℂ)‖
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hx.1])]
    exact hx.1
  isCompact_union := by
    have h1 : slit d ∪ Metric.closedBall 0 1 = (fun x : ℝ => (x : ℂ)) '' Set.Icc 1 (1 + d) ∪ Metric.closedBall 0 1 := by
      ext z
      constructor
      · rintro (⟨x, hx, rfl⟩ | h)
        · exact Or.inl ⟨x, ⟨hx.1.le, hx.2⟩, rfl⟩
        · exact Or.inr h
      · rintro (⟨x, hx, rfl⟩ | h)
        · rcases hx.1.eq_or_lt with h | h
          · right; rw [← h]; simp
          · exact Or.inl ⟨x, ⟨h, hx.2⟩, rfl⟩
        · exact Or.inr h
    rw [h1]
    exact (isCompact_Icc.image Complex.continuous_ofReal).union (isCompact_closedBall _ _)
  conj_mem := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx, by simp⟩
  closure_inter := by
    rw [closure_slit hd]
    ext z
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, h⟩
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hx.1])] at h
      have : x = 1 := le_antisymm h hx.1
      simp [this]
    · rintro rfl
      exact ⟨⟨1, ⟨le_rfl, by linarith⟩, by simp⟩, by simp⟩
  convex := (convex_Ioc 1 (1 + d)).linear_image Complex.ofRealCLM.toLinearMap

lemma slit_attach {c : ℝ} (hc : 0 < c) : IsAttachingMap (slit (slitLength c)) c (sf c) where
  differentiableOn := fun z hz => (sf_diffAt hz).differentiableWithinAt
  continuousOn := fun z hz => (sf_contAt hz).continuousWithinAt
  bijOn := by
    have hE : 0 < Real.exp c := Real.exp_pos c
    have he : (Real.exp c : ℂ) ≠ 0 := by exact_mod_cast hE.ne'
    have hE1 : 1 < Real.exp c := by linarith [Real.add_one_lt_exp hc.ne']
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      have hz1 : 1 < ‖z‖ := hz
      refine ⟨sf_norm hc hz1, ?_⟩
      rintro ⟨x, hx, hxz⟩
      have h1 : J (sf c z) = ((x + x⁻¹ : ℝ) : ℂ) := by rw [← hxz, J_ofReal]
      have h2 := (slit_iff hc hx.1.le).mp hx.2
      have h3 := two_le_add_inv (show 0 < x by linarith [hx.1])
      have := circle_of hc (ne_zero_of_ext hz1) (by linarith) h2 h1
      linarith
    · intro z hz w hw h
      have hz1 : 1 < ‖z‖ := hz
      have hw1 : 1 < ‖w‖ := hw
      have h1 := J_sf hc (ne_zero_of_ext hz1)
      have h2 := J_sf hc (ne_zero_of_ext hw1)
      rw [h, h2] at h1
      have h3 : (Real.exp c : ℂ) * (J w - J z) = 0 := by linear_combination h1
      have h4 := sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left he)
      exact J_inj hz1 hw1 h4.symm
    · rintro w ⟨hw, hwP⟩
      have hw1 : 1 < ‖w‖ := hw
      have hw0 := ne_zero_of_ext hw1
      obtain ⟨z, hz, hJz⟩ := J_surj ((J w + 2) / (Real.exp c : ℂ) - 2) (by
        intro x hx h
        have hx' := abs_le.mp hx
        have h1 : J w = ((Real.exp c * (x + 2) - 2 : ℝ) : ℂ) := by
          push_cast [-Complex.ofReal_exp]
          field_simp at h
          linear_combination h
        by_cases h2 : Real.exp c * (x + 2) - 2 ≤ 2
        · have := J_real hw0 (abs_le.mpr ⟨by nlinarith, h2⟩) h1
          linarith
        · obtain ⟨u, hu, rfl⟩ := real_of_J hw1.le (not_le.mp h2).le h1
          apply hwP
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at hw1
          refine ⟨u, ⟨hw1, (slit_iff hc hu).mpr ?_⟩, rfl⟩
          rw [J_ofReal] at h1
          have h3 : u + u⁻¹ = Real.exp c * (x + 2) - 2 := by exact_mod_cast h1
          rw [h3]; nlinarith)
      refine ⟨z, hz, J_inj (sf_norm hc hz) hw1 ?_⟩
      rw [J_sf hc (ne_zero_of_ext hz), hJz]
      field_simp; ring
  isBigO := by
    refine Asymptotics.IsBigO.of_bound (3 * Real.exp c + 3) ?_
    have hev : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, 1 < ‖z‖ :=
      tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 1)
    filter_upwards [hev] with z hz
    have h1 := J_sf hc (ne_zero_of_ext hz)
    have h2 : sf c z - (Real.exp c : ℂ) * z = (Real.exp c : ℂ) * z⁻¹ + 2 * (Real.exp c : ℂ) - 2 - (sf c z)⁻¹ := by
      unfold J at h1; linear_combination h1
    have h3 : ‖z⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hz.le
    have h4 : ‖(sf c z)⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ (sf_norm hc hz).le
    have hE : 0 < Real.exp c := Real.exp_pos c
    rw [h2]
    calc _ ≤ ‖(Real.exp c : ℂ) * z⁻¹‖ + ‖(2 * Real.exp c : ℂ)‖ + ‖(2 : ℂ)‖ + ‖(sf c z)⁻¹‖ := by
          refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
      _ ≤ Real.exp c * 1 + 2 * Real.exp c + 2 + 1 := by
          have e1 : ‖(Real.exp c : ℂ)‖ = Real.exp c := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hE]
          rw [norm_mul, norm_mul, e1]
          simp only [Complex.norm_ofNat]
          nlinarith
      _ = (3 * Real.exp c + 3) * ‖(1 : ℝ)‖ := by rw [norm_one]; ring

lemma slit_base {c : ℝ} (hc : 0 < c) : IsBaseAngle (slit (slitLength c)) (sf c) (bQ c) := by
  have hE : 0 < Real.exp c := Real.exp_pos c
  have he : (Real.exp c : ℂ) ≠ 0 := by exact_mod_cast hE.ne'
  have hend : ∀ θ : ℝ, Real.cos θ = Real.cos (bQ c) →
      rr (Complex.exp ((bQ c : ℂ) * Complex.I)) (Complex.exp (((-bQ c : ℝ) : ℂ) * Complex.I))
        (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ = 0 → sf c (Complex.exp ((θ : ℂ) * Complex.I)) = 1 := by
    intro θ h1 h2
    have hn : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have h3 := J_of_norm_one hn
    rw [Complex.exp_ofReal_mul_I_re, h1, cos_bQ hc] at h3
    unfold sf
    rw [h2, add_zero]
    have h4 : (Real.exp c : ℂ) / 4 * Complex.exp ((θ : ℂ) * Complex.I) * (1 + (Complex.exp ((θ : ℂ) * Complex.I))⁻¹) ^ 2 =
        (Real.exp c : ℂ) / 4 * (J (Complex.exp ((θ : ℂ) * Complex.I)) + 2) := by
      unfold J
      have := Complex.exp_ne_zero ((θ : ℂ) * Complex.I)
      field_simp; ring
    rw [h4, h3]; push_cast [-Complex.ofReal_exp]; field_simp; ring
  refine ⟨bQ_pos hc, bQ_lt c, hend _ rfl ?_, hend _ (Real.cos_neg _) ?_, ?_⟩
  · unfold rr
    rw [mul_inv_cancel₀ (Complex.exp_ne_zero _), sub_self, Complex.zero_cpow (by simp), zero_mul]
  · unfold rr
    rw [mul_inv_cancel₀ (Complex.exp_ne_zero _), sub_self, Complex.zero_cpow (by simp), mul_zero]
  · intro θ h1 h2
    have hθ : |θ| ≤ Real.pi := abs_le.mpr ⟨by linarith, h2⟩
    have hn : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have hJ : J (sf c (Complex.exp ((θ : ℂ) * Complex.I))) = ((Real.exp c * (2 * Real.cos θ + 2) - 2 : ℝ) : ℂ) := by
      rw [J_sf hc (Complex.exp_ne_zero _), J_of_norm_one hn, Complex.exp_ofReal_mul_I_re]; push_cast [-Complex.ofReal_exp]; ring
    have hcb : Real.exp c * (2 * Real.cos (bQ c) + 2) - 2 = 2 := by rw [cos_bQ hc]; field_simp; ring
    rw [closure_slit (slitLength_pos hc)]
    constructor
    · rintro ⟨u, hu, huz⟩
      by_contra hcon
      have h3 : Real.cos θ < Real.cos (bQ c) := by
        rw [← Real.cos_abs θ]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi (bQ_pos hc).le hθ (not_le.mp hcon)
      simp only at huz
      rw [← huz, J_ofReal] at hJ
      have h4 : u + u⁻¹ = Real.exp c * (2 * Real.cos θ + 2) - 2 := by exact_mod_cast hJ
      have h5 := two_le_add_inv (show 0 < u by linarith [hu.1])
      nlinarith
    · intro hle
      have h3 : Real.cos (bQ c) ≤ Real.cos θ := by
        rw [← Real.cos_abs θ]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (bQ_lt c).le hle
      have h4 : 1 ≤ ‖sf c (Complex.exp ((θ : ℂ) * Complex.I))‖ :=
        norm_ge_of_ext (fun z hz => (sf_contAt hz).continuousWithinAt) (fun z hz => sf_norm hc hz) hn.ge
      obtain ⟨u, hu, huz⟩ := real_of_J h4 (by nlinarith) hJ
      refine ⟨u, ⟨hu, (slit_iff hc hu).mpr ?_⟩, huz.symm⟩
      rw [huz, J_ofReal] at hJ
      have h5 : u + u⁻¹ = Real.exp c * (2 * Real.cos θ + 2) - 2 := by exact_mod_cast hJ
      rw [h5]
      nlinarith [Real.cos_le_one θ]

theorem sol :
    IsStable (fun c => slit (slitLength c)) 4 ∧
      ∀ (P : ℝ → Set ℂ) (κ : ℝ≥0∞), κ < 4 → ¬ IsStable P κ := by
  have hlim : Tendsto (fun c : ℝ => ENNReal.ofReal (bQ c ^ 2 / c)) (𝓝[>] 0) (𝓝 4) := by
    have := (ENNReal.continuous_ofReal.tendsto 4).comp bQ_lim
    rw [show ENNReal.ofReal 4 = 4 by norm_num] at this
    exact this
  refine ⟨⟨sf, bQ, fun c hc => ⟨slit_particle (slitLength_pos hc), slit_attach hc, slit_base hc⟩, hlim⟩, ?_⟩
  rintro P κ hκ ⟨f, β, hall, hβ⟩
  refine absurd (le_of_tendsto_of_tendsto hlim hβ ?_) (not_le.mpr hκ)
  filter_upwards [self_mem_nhdsWithin] with c hc
  have hc0 : 0 < c := hc
  obtain ⟨-, hf, hb⟩ := hall c hc0
  have h1 := key hf hb
  have hE : 0 < Real.exp c := Real.exp_pos c
  have h2 : Real.cos (β c) ≤ Real.cos (bQ c) := by
    have h3 := Real.cos_sq (β c / 2)
    rw [show 2 * (β c / 2) = β c by ring] at h3
    have h4 : Real.cos (β c / 2) ^ 2 ≤ 1 / Real.exp c := by rw [le_div_iff₀ hE]; linarith
    rw [cos_bQ hc0]
    have h5 : 2 / Real.exp c = 2 * (1 / Real.exp c) := by ring
    rw [h5]; linarith
  have h3 : bQ c ≤ β c := by
    by_contra hcon
    have := Real.cos_lt_cos_of_nonneg_of_le_pi hb.pos.le (bQ_lt c).le (not_le.mp hcon)
    linarith
  have h4 := bQ_pos hc0
  refine ENNReal.ofReal_le_ofReal ?_
  gcongr

end OMA.P_arxiv_2003_13632_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_13632_c2.main :=
  OMA.P_arxiv_2003_13632_c2.sol
