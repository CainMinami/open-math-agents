import OMAStatements.S_mo_406523_c2

open MeasureTheory Laplacian FourierTransform Real Set
open scoped SchwartzMap
open OMA.S_mo_406523_c2

noncomputable section
namespace WaveDecay

abbrev Field := 𝓢(Space, ℝ)
abbrev Spectrum := 𝓢(Space, ℂ)

private lemma differentiate {f : ℝ → Field} {d : Field} {t : ℝ}
    (h : HasDerivAt f d t) (L : Field →L[ℝ] ℝ) :
    HasDerivAt (fun s => L (f s)) (L d) t := by
  constructor
  obtain ⟨hr⟩ := h.hasFDerivAt
  have h' := L.isBigOTVS_comp.trans_isLittleOTVS hr
  simpa only [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply, map_sub, map_smul] using h'

private def liftC : Field →L[ℝ] Spectrum :=
  SchwartzMap.postcompCLM Complex.ofRealCLM

private def spec : Field →L[ℝ] Spectrum :=
  (fourierCLM ℝ Spectrum).comp liftC

private def mode (ξ : Space) (P : ℂ →L[ℝ] ℝ) : Field →L[ℝ] ℝ :=
  P.comp ((BoundedContinuousFunction.evalCLM ℝ ξ).comp
    ((SchwartzMap.toBoundedContinuousFunctionCLM ℝ Space ℂ).comp spec))

private lemma lift_lap (f : Field) : liftC (Δ f) = Δ (liftC f) := by
  ext1 x
  rw [SchwartzMap.laplacian_apply]
  change Complex.ofRealCLM (Δ f x) = Δ (Complex.ofRealCLM ∘ ⇑f) x
  rw [SchwartzMap.laplacian_apply]
  exact ((f.smooth 2).contDiffAt.laplacian_CLM_comp_left (l := Complex.ofRealCLM)).symm

private lemma spec_lap (f : Field) (ξ : Space) :
    spec (Δ f) ξ = - (2 * π * ‖ξ‖) ^ 2 • spec f ξ := by
  change 𝓕 (liftC (Δ f)) ξ = _ • 𝓕 (liftC f) ξ
  have hg : (fun y : Space => ‖y‖ ^ 2).HasTemperateGrowth := by fun_prop
  rw [lift_lap, SchwartzMap.laplacian_eq_fourierMultiplierCLM,
    SchwartzMap.fourierMultiplierCLM_apply, fourier_smul, fourier_fourierInv_eq,
    smul_apply, SchwartzMap.smulLeftCLM_apply_apply hg, smul_smul]
  simp only [mul_pow, neg_mul]

private def a (t : ℝ) := t ^ (1/3 : ℝ)

private lemma a_pos {t : ℝ} (ht : 0 < t) : 0 < a t := Real.rpow_pos_of_pos ht _

private lemma a_cube {t : ℝ} (ht : 0 < t) : a t ^ 3 = t := by
  unfold a
  rw [← Real.rpow_mul_natCast ht.le]
  norm_num

private lemma da {t : ℝ} (ht : 0 < t) :
    HasDerivAt a (1 / (3 * a t ^ 2)) t := by
  refine (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).congr_deriv ?_
  rw [show (1/3 : ℝ) - 1 = -(1/3 * (↑(2 : ℕ) : ℝ)) by norm_num,
    Real.rpow_neg ht.le, Real.rpow_mul_natCast ht.le]
  unfold a
  ring

private lemma decayPow {t : ℝ} (ht : 0 < t) : t ^ (-4/3 : ℝ) = (a t ^ 4)⁻¹ := by
  rw [show (-4/3 : ℝ) = -(1/3 * (↑(4 : ℕ) : ℝ)) by norm_num,
    Real.rpow_neg ht.le, Real.rpow_mul_natCast ht.le]
  rfl

private lemma increasing {f : ℝ → ℝ}
    (h : ∀ t : ℝ, 1 ≤ t → ∃ d : ℝ, HasDerivAt f d t ∧ 0 ≤ d)
    {t : ℝ} (ht : 1 ≤ t) : f 1 ≤ f t := by
  have hm : MonotoneOn f (Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · exact fun s hs => (h s hs).choose_spec.1.continuousAt.continuousWithinAt
    · exact fun s hs => (h s (interior_subset hs)).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro s hs
      obtain ⟨d, hd, hd0⟩ := h s (interior_subset hs)
      exact hd.deriv.symm ▸ hd0
  exact hm (by simp) (mem_Ici.mpr ht) ht

/- 对单个实 Fourier 分量 u，记 r = u'。设 a = t^(1/3)，则 V = a (t u)'。
   在共形时间 3a 下，V 和 Q 满足频率为 k 的简谐振子方程。 -/
private def B (u r : ℝ → ℝ) (t : ℝ) := u t + t * r t
private def V (u r : ℝ → ℝ) (t : ℝ) := a t * B u r t
private def Q (k : ℝ) (u r : ℝ → ℝ) (t : ℝ) := B u r t / 3 - k^2 * a t ^ 2 * u t

private def Equation (k : ℝ) (u r : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → HasDerivAt u (r t) t ∧
    HasDerivAt r (t ^ (-4/3 : ℝ) * (-(k^2) * u t) - 2 / t * r t) t

private lemma oscillator {k : ℝ} {u r : ℝ → ℝ} (h : Equation k u r)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (V u r) (Q k u r t / a t ^ 2) t ∧
    HasDerivAt (Q k u r) (-k^2 * V u r t / a t ^ 2) t := by
  obtain ⟨hu, hr⟩ := h t ht
  have ha := a_pos ht
  have hb : HasDerivAt (B u r) (-k^2 * u t / a t) t := by
    refine (hu.add ((hasDerivAt_id' t).mul hr)).congr_deriv ?_
    rw [decayPow ht]
    field_simp
    linear_combination k^2 * u t * (a_cube ht)
  constructor
  · refine ((da ht).mul hb).congr_deriv ?_
    unfold Q
    field_simp
    ring
  · refine ((hb.div_const 3).sub ((((da ht).fun_pow 2).const_mul (k^2)).mul hu)).congr_deriv ?_
    unfold V B
    norm_num
    field_simp
    linear_combination -3 * k^2 * r t * (a_cube ht)

/- 利用 (k V)² + Q² 守恒控制 V。初值 Q 只引入一个因子 1/k。 -/
private lemma bound_V {k M : ℝ} {u r : ℝ → ℝ}
    (h : Equation k u r) (hk : 0 < k)
    (hM : |V u r 1| + |Q k u r 1| / k ≤ M) {t : ℝ} (ht : 1 ≤ t) :
    |V u r t| ≤ M := by
  let E := fun s => (k * V u r s)^2 + Q k u r s ^ 2
  have hE : E t ≤ E 1 := by
    apply neg_le_neg_iff.mp
    apply increasing (f := fun s => -E s) _ ht
    intro s hs
    obtain ⟨hv, hq⟩ := oscillator h (zero_lt_one.trans_le hs)
    refine ⟨0, ?_, le_rfl⟩
    refine ((((hv.const_mul k).fun_pow 2).add (hq.fun_pow 2)).neg).congr_deriv ?_
    ring
  have hkv : |k * V u r t| ≤ k * |V u r 1| + |Q k u r 1| := by
    apply abs_le_of_sq_le_sq _ (by positivity)
    calc
      _ ≤ E t := le_add_of_nonneg_right (sq_nonneg _)
      _ ≤ E 1 := hE
      _ ≤ _ := by
        unfold E
        rw [add_sq, mul_pow, mul_pow, sq_abs, sq_abs]
        linarith only [show 0 ≤ 2 * (k * |V u r 1|) * |Q k u r 1| by positivity]
  rw [abs_mul, abs_of_pos hk] at hkv
  refine le_trans ?_ hM
  apply le_of_mul_le_mul_left _ hk
  rwa [mul_add, mul_div_cancel₀ _ hk.ne']

private lemma comparison {z d : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (h1 : z 1 ≤ M)
    (h : ∀ s : ℝ, 1 ≤ s → HasDerivAt z (d s) s ∧ a s * d s ≤ M)
    {t : ℝ} (ht : 1 ≤ t) : z t ≤ 2 * M * a t ^ 2 := by
  have hinc : 2 * M * a 1 ^ 2 - z 1 ≤ 2 * M * a t ^ 2 - z t := by
    apply increasing (f := fun s => 2 * M * a s ^ 2 - z s) _ ht
    intro s hs
    have hs0 := zero_lt_one.trans_le hs
    have ha := a_pos hs0
    obtain ⟨hz, hd⟩ := h s hs
    refine ⟨4 * M / (3 * a s) - d s, ?_, ?_⟩
    · refine ((((da hs0).fun_pow 2).const_mul (2 * M)).sub hz).congr_deriv ?_
      norm_num
      field_simp
      ring
    · apply sub_nonneg.mpr
      apply (le_div_iff₀ (by positivity : 0 < 3 * a s)).mpr
      linarith
  rw [show a 1 = 1 by simp [a]] at hinc
  linarith

/- 对 ±t u 分别应用比较估计，再用 a⁴ r = V - a u 恢复速度。 -/
private lemma velocity {k M : ℝ} {u r : ℝ → ℝ}
    (h : Equation k u r) (hk : 0 < k) (hu : |u 1| ≤ M)
    (hm : |V u r 1| + |Q k u r 1| / k ≤ M) {t : ℝ} (ht : 1 ≤ t) :
    |r t| ≤ 3 * M * t ^ (-4/3 : ℝ) := by
  have hM := (abs_nonneg _).trans hu
  have dz (s : ℝ) (hs : 1 ≤ s) : HasDerivAt (fun y => y * u y) (B u r s) s := by
    simpa only [one_mul, B] using
      (hasDerivAt_id' s).fun_mul (h s (zero_lt_one.trans_le hs)).1
  have hz : |t * u t| ≤ 2 * M * a t ^ 2 := by
    apply abs_le.mpr
    constructor
    · apply neg_le.mp
      exact comparison (z := fun s => -(s * u s)) (d := fun s => -B u r s) hM
        (by simpa using (neg_le_abs (u 1)).trans hu)
        (fun s hs => ⟨(dz s hs).neg, by
          rw [mul_neg]
          exact (neg_le_abs _).trans (bound_V h hk hm hs)⟩) ht
    · exact comparison (z := fun s => s * u s) (d := B u r) hM
        (by simpa using (le_abs_self (u 1)).trans hu)
        (fun s hs => ⟨dz s hs, (le_abs_self _).trans (bound_V h hk hm hs)⟩) ht
  have ht0 := zero_lt_one.trans_le ht
  have ha := a_pos ht0
  have hu' : |a t * u t| ≤ 2 * M := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos ha)
    rw [← abs_of_pos (sq_pos_of_pos ha), ← abs_mul, ← mul_assoc, ← pow_succ, a_cube ht0,
      abs_of_pos (sq_pos_of_pos ha), mul_comm (a t ^ 2)]
    exact hz
  rw [decayPow ht0, ← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < a t ^ 4)]
  calc
    _ = |V u r t - a t * u t| := by
      rw [show V u r t - a t * u t = r t * a t ^ 4 by
        unfold V B
        linear_combination -a t * r t * (a_cube ht0), abs_mul, abs_of_pos (by positivity : 0 < a t ^ 4)]
    _ ≤ |V u r t| + |a t * u t| := abs_sub _ _
    _ ≤ _ := by linarith only [bound_V h hk hm ht, hu']

/- 单位球内利用 1/‖ξ‖ 在三维局部可积，球外直接利用 Schwartz 衰减。 -/
private lemma integrable_quot (F : Spectrum) :
    Integrable (fun ξ : Space => ‖F ξ‖ / ‖ξ‖) volume := by
  have meas : AEStronglyMeasurable (fun ξ : Space => ‖F ξ‖ / ‖ξ‖) volume :=
    (F.continuous.norm.measurable.div measurable_norm).aestronglyMeasurable
  let S := Metric.ball (0 : Space) 1
  have inside : IntegrableOn (fun ξ : Space => ‖F ξ‖ / ‖ξ‖) S volume := by
    apply integrableOn_ball_of_norm_le_rpow (C := ‖F.toBoundedContinuousFunction‖)
      (α := 1) (by simp [Space]) (by simp [Space]) _ meas
    filter_upwards with ξ
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖F ξ‖ / ‖ξ‖),
      Real.rpow_neg_one, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (F.toBoundedContinuousFunction.norm_coe_le_norm ξ)
      (norm_nonneg _)
  have outside : IntegrableOn (fun ξ : Space => ‖F ξ‖ / ‖ξ‖) Sᶜ volume := by
    apply F.integrable.norm.integrableOn.mono' meas.restrict
    filter_upwards [ae_restrict_mem (show MeasurableSet Sᶜ from measurableSet_ball.compl)] with ξ hξ
    have hξ' : 1 ≤ ‖ξ‖ := le_of_not_gt fun hl => hξ (mem_ball_zero_iff.mpr hl)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖F ξ‖ / ‖ξ‖)]
    exact div_le_self (norm_nonneg _) hξ'
  simpa using inside.union outside

private lemma inversion (f : Field) (x : Space) :
    ‖f x‖ ≤ ∫ ξ : Space, ‖spec f ξ‖ := by
  have he : (𝓕⁻ (spec f)) x = (f x : ℂ) := by
    change (𝓕⁻ (𝓕 (liftC f))) x = _
    rw [fourierInv_fourier_eq]
    rfl
  rw [← Complex.norm_real, ← he, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  exact (norm_integral_le_integral_norm _).trans_eq (by simp only [Circle.norm_smul])

private def weight (f g : Field) (ξ : Space) : ℝ :=
  ‖spec f ξ‖ + ‖spec (f + g) ξ‖ +
    ‖spec ((1/3 : ℝ) • (f + g) + Δ f) ξ‖ / ‖ξ‖

private lemma weight_integrable (f g : Field) : Integrable (weight f g) volume :=
  ((spec f).integrable.norm.add (spec (f + g)).integrable.norm).add
    (integrable_quot (spec ((1/3 : ℝ) • (f + g) + Δ f)))

private lemma mode_lap (f : Field) (ξ : Space) (P : ℂ →L[ℝ] ℝ) :
    mode ξ P (Δ f) = -(2 * π * ‖ξ‖)^2 * mode ξ P f := by
  change P (spec (Δ f) ξ) = _ * P (spec f ξ)
  rw [spec_lap, map_smul, smul_eq_mul]

variable {φ v : ℝ → Field}
    (hw : ∀ t : ℝ, 0 < t → HasDerivAt φ (v t) t ∧
      HasDerivAt v (t ^ (-4 / 3 : ℝ) • Δ (φ t) - (2 / t) • v t) t)

include hw in
private lemma projection (ξ : Space) (hξ : ξ ≠ 0) (P : ℂ →L[ℝ] ℝ)
    (hP : ∀ z, |P z| ≤ ‖z‖) {t : ℝ} (ht : 1 ≤ t) :
    |P (spec (v t) ξ)| ≤ 3 * weight (φ 1) (v 1) ξ * t ^ (-4/3 : ℝ) := by
  let k := 2 * π * ‖ξ‖
  let L := mode ξ P
  let u := fun s => L (φ s)
  let r := fun s => L (v s)
  have hξ0 := norm_pos_iff.mpr hξ
  have hkn : ‖ξ‖ ≤ k := le_mul_of_one_le_left hξ0.le (by linarith [Real.pi_gt_three])
  have hk : 0 < k := hξ0.trans_le hkn
  have h : Equation k u r := by
    intro s hs
    obtain ⟨hφ, hv⟩ := hw s hs
    refine ⟨differentiate hφ L, ?_⟩
    have hd := differentiate hv (mode ξ P)
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mode_lap] at hd
    exact hd
  have bound (f : Field) : |L f| ≤ ‖spec f ξ‖ := hP _
  apply velocity h hk _ _ ht
  · exact (bound (φ 1)).trans (by unfold weight; exact
      (le_add_of_nonneg_right (norm_nonneg _)).trans (le_add_of_nonneg_right (by positivity)))
  · have hV : V u r 1 = L (φ 1 + v 1) := by simp [V, B, a, u, r]
    have hQ : Q k u r 1 = L ((1/3 : ℝ) • (φ 1 + v 1) + Δ (φ 1)) := by
      unfold Q B u r a L k
      rw [map_add, map_smul, map_add, smul_eq_mul, mode_lap, Real.one_rpow]
      ring
    rw [hV, hQ]
    unfold weight
    exact add_le_add ((bound _).trans (le_add_of_nonneg_left (norm_nonneg _)))
      (div_le_div₀ (norm_nonneg _) (bound _) hξ0 hkn)

include hw in
private lemma freq_bound {t : ℝ} (ht : 1 ≤ t) :
    ∀ᵐ ξ : Space ∂volume, ‖spec (v t) ξ‖ ≤
      6 * weight (φ 1) (v 1) ξ * t ^ (-4/3 : ℝ) := by
  have hn : ∀ᵐ ξ : Space ∂volume, ξ ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hn] with ξ hξ
  have hr := projection hw ξ hξ Complex.reCLM Complex.abs_re_le_norm ht
  have hi := projection hw ξ hξ Complex.imCLM Complex.abs_im_le_norm ht
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  exact (add_le_add hr hi).trans_eq (by ring)

include hw in
theorem decay :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ T : ℝ, 0 < T ∧ ∀ t ≥ T,
      eLpNormEssSup (v t : Space → ℝ) volume ≤ ENNReal.ofReal (C * t ^ (-4/3 : ℝ)) := by
  let G := fun ξ => 6 * weight (φ 1) (v 1) ξ
  have hG : Integrable G volume := (weight_integrable (φ 1) (v 1)).const_mul 6
  refine ⟨∫ ξ, G ξ, integral_nonneg (fun ξ => ?_), 1, zero_lt_one, ?_⟩
  · unfold G weight
    positivity
  intro t ht
  apply eLpNormEssSup_le_of_ae_enorm_bound
  filter_upwards with x
  rw [← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  refine (inversion (v t) x).trans ?_
  rw [← integral_mul_const]
  exact integral_mono_ae (spec (v t)).integrable.norm (hG.mul_const _) (freq_bound hw ht)

end WaveDecay
end

theorem OMA.solution : type_of% @OMA.S_mo_406523_c2.main := by
  intro φ v hw
  exact WaveDecay.decay hw
