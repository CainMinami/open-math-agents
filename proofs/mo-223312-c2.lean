import OMAStatements.S_mo_223312_c2

open MeasureTheory Filter Set InformationTheory
open scoped ENNReal Real Topology

namespace OMA.S_mo_223312_c2

/- 旋转不变性。将圆周上的积分变量平移 arg y − arg x，同时消去两个相位。
剩余角积分正是 Bessel 函数的积分表示。 -/
local instance period_positive : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

local instance phase_probability : IsProbabilityMeasure phaseLaw :=
  inferInstanceAs (IsProbabilityMeasure (@AddCircle.haarAddCircle (2 * π) _))

local instance phase_invariant : Measure.IsAddLeftInvariant phaseLaw :=
  inferInstanceAs (Measure.IsAddLeftInvariant (@AddCircle.haarAddCircle (2 * π) _))

private lemma phase_cont : Continuous (fun θ : AddCircle (2 * π) => (θ.toCircle : ℂ)) :=
  continuous_subtype_val.comp AddCircle.continuous_toCircle

private lemma phase_repr (x : ℂ) :
    (‖x‖ : ℂ) * (AddCircle.toCircle (x.arg : AddCircle (2 * π)) : ℂ) = x := by
  rw [AddCircle.toCircle_apply_mk, div_self Real.two_pi_pos.ne', one_mul, Circle.coe_exp,
    Complex.norm_mul_exp_arg_mul_I]

private lemma channel_real (a r : ℝ) : channel a r = radial a r := by
  unfold channel radial besselI0
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun θ => ?_
  dsimp only
  rw [← Real.exp_add, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
    Complex.normSq_mul, Circle.normSq_coe, Complex.normSq_ofReal, Complex.normSq_ofReal]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
    Complex.conj_im]
  congr 1
  ring

private lemma channel_radial (x y : ℂ) : channel x y = radial ‖x‖ ‖y‖ := by
  rw [← channel_real]
  let a : AddCircle (2 * π) := x.arg
  let b : AddCircle (2 * π) := y.arg
  unfold channel
  rw [← integral_add_left_eq_self _ (b - a)]
  apply integral_congr_ae
  refine Eventually.of_forall fun θ => ?_
  dsimp only
  have h : y - (AddCircle.toCircle (b - a + θ) : ℂ) * x =
      (AddCircle.toCircle b : ℂ) * ((‖y‖ : ℂ) - (θ.toCircle : ℂ) * (‖x‖ : ℂ)) := by
    have hx : (‖x‖ : ℂ) * (a.toCircle : ℂ) = x := phase_repr x
    have hy : (‖y‖ : ℂ) * (b.toCircle : ℂ) = y := phase_repr y
    have ht : (AddCircle.toCircle (b - a + θ) : ℂ) * (a.toCircle : ℂ) =
        (b.toCircle : ℂ) * (θ.toCircle : ℂ) := by
      rw [← Circle.coe_mul, ← AddCircle.toCircle_add, show b - a + θ + a = b + θ by abel,
        AddCircle.toCircle_add, Circle.coe_mul]
    rw [mul_sub, mul_comm _ (‖y‖ : ℂ), hy, ← mul_assoc, ← ht, mul_assoc, mul_comm _ (‖x‖ : ℂ), hx]
  rw [h, norm_mul, Circle.norm_coe, one_mul]

private lemma exp_bound (z : ℂ) : ‖Real.exp (-(‖z‖ ^ 2))‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact neg_nonpos.mpr (sq_nonneg _)

private lemma channel_cont : Continuous (fun p : ℂ × ℂ => channel p.1 p.2) := by
  unfold channel
  refine continuous_of_dominated (bound := fun _ => 1) (fun p => ?_) (fun p =>
    Eventually.of_forall fun θ => exp_bound _) (integrable_const _) ?_
  · exact ((continuous_const.sub (phase_cont.mul continuous_const)).norm.pow 2).neg.rexp.aestronglyMeasurable
  · exact Eventually.of_forall fun θ => by fun_prop

private lemma channel_nonneg (x y : ℂ) : 0 ≤ channel x y :=
  integral_nonneg fun _ => (Real.exp_pos _).le

private lemma channel_bound (x y : ℂ) : ‖channel x y‖ ≤ 1 := by
  unfold channel
  apply le_trans (norm_integral_le_of_norm_le_const (C := 1)
    (Eventually.of_forall fun θ => exp_bound _))
  simp

private lemma entropy_bound (x y : ℂ) : ‖Real.negMulLog (channel x y)‖ ≤ 1 := by
  have hn := channel_nonneg x y
  have hu := (le_abs_self (channel x y)).trans (channel_bound x y)
  rw [Real.norm_of_nonneg (Real.negMulLog_nonneg hn hu)]
  exact (Real.negMulLog_le_one_sub_self hn).trans (sub_le_self _ hn)

private lemma chan_left (y : ℂ) : Continuous fun x => channel x y :=
  channel_cont.comp (continuous_id.prodMk continuous_const)

private lemma chan_right (x : ℂ) : Continuous (channel x) :=
  channel_cont.comp (continuous_const.prodMk continuous_id)

private lemma gap_cont (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    Continuous (fun y => infoGap μ fun x => channel x y) := by
  unfold infoGap
  refine (Real.continuous_negMulLog.comp ?_).sub ?_
  · exact continuous_of_dominated
      (fun y => (chan_left y).aestronglyMeasurable)
      (fun y => Eventually.of_forall fun x => channel_bound x y)
      (integrable_const 1) (Eventually.of_forall chan_right)
  · exact continuous_of_dominated
      (fun y => (Real.continuous_negMulLog.comp (chan_left y)).aestronglyMeasurable)
      (fun y => Eventually.of_forall fun x => entropy_bound x y)
      (integrable_const 1) (Eventually.of_forall fun x =>
        Real.continuous_negMulLog.comp (chan_right x))

/- 先对输出、再对均匀相位积分，验证条件密度总质量为一。 -/
private lemma gaussian_integral (w : ℂ) {b : ℝ} (hb : 0 < b) :
    (∫⁻ y : ℂ, ENNReal.ofReal (Real.exp (-b * ‖y - w‖ ^ 2))) = ENNReal.ofReal (π / b) := by
  have h : (∫ y : ℂ, Real.exp (-b * ‖y - w‖ ^ 2)) = π / b := by
    rw [integral_sub_right_eq_self (fun y : ℂ => Real.exp (-b * ‖y‖ ^ 2)) w,
      GaussianFourier.integral_rexp_neg_mul_sq_norm hb, Complex.finrank_real_complex]
    norm_num
  rw [← ofReal_integral_eq_lintegral_ofReal
    (Integrable.of_integral_ne_zero (h.trans_ne (by positivity)))
    (Eventually.of_forall fun _ => (Real.exp_pos _).le), h]

private lemma channel_lintegral (x y : ℂ) :
    ENNReal.ofReal (channel x y) =
      ∫⁻ θ, ENNReal.ofReal (Real.exp (-(‖y - (AddCircle.toCircle θ : ℂ) * x‖ ^ 2))) ∂phaseLaw := by
  refine ofReal_integral_eq_lintegral_ofReal (Integrable.of_bound ?_ 1 ?_)
    (Eventually.of_forall fun _ => (Real.exp_pos _).le)
  · exact ((continuous_const.sub (phase_cont.mul continuous_const)).norm.pow 2).neg.rexp.aestronglyMeasurable
  · exact Eventually.of_forall fun _ => exp_bound _

private lemma phase_joint (x : ℂ) :
    Continuous (fun u : ℂ × AddCircle (2 * π) =>
      Real.exp (-(‖u.1 - (AddCircle.toCircle u.2 : ℂ) * x‖ ^ 2))) :=
  ((continuous_fst.sub ((phase_cont.comp continuous_snd).mul continuous_const)).norm.pow 2).neg.rexp

private lemma normalized_channel (x : ℂ) :
    (∫⁻ y : ℂ, ENNReal.ofReal (channel x y / π)) = 1 := by
  simp_rw [ENNReal.ofReal_div_of_pos Real.pi_pos, div_eq_mul_inv]
  rw [lintegral_mul_const _ (chan_right x).measurable.ennreal_ofReal]
  simp_rw [channel_lintegral]
  rw [lintegral_lintegral_swap (phase_joint x).measurable.ennreal_ofReal.aemeasurable]
  have h (w : ℂ) : (∫⁻ y : ℂ, ENNReal.ofReal (Real.exp (-(‖y - w‖ ^ 2)))) =
      ENNReal.ofReal π := by simpa using gaussian_integral w (b := 1) one_pos
  simp_rw [h]
  rw [lintegral_const, measure_univ, mul_one, ENNReal.mul_inv_cancel (by positivity)
    ENNReal.ofReal_ne_top]

private lemma input_integrable (μ : Measure ℂ) [IsProbabilityMeasure μ] (y : ℂ) :
    Integrable (fun x => channel x y) μ :=
  Integrable.of_bound (chan_left y).aestronglyMeasurable 1
    (Eventually.of_forall fun x => channel_bound x y)

private lemma density_meas :
    Measurable (fun z : ℂ × ℂ => ENNReal.ofReal (channel z.1 z.2 / π)) :=
  (channel_cont.div_const π).measurable.ennreal_ofReal

private lemma fst_joint (μ : Measure ℂ) [IsProbabilityMeasure μ] : (joint μ).fst = μ := by
  ext1 s hs
  rw [Measure.fst_apply hs, ← prod_univ, joint, withDensity_apply _ (hs.prod MeasurableSet.univ),
    setLIntegral_prod _ density_meas.aemeasurable]
  simp [normalized_channel]

private lemma joint_prob (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (joint μ) := by
  constructor
  rw [← Measure.fst_univ, fst_joint, measure_univ]

private noncomputable def mixture (μ : Measure ℂ) (y : ℂ) : ℝ :=
  ∫ x, channel x y ∂μ

private lemma mixture_cont (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    Continuous (mixture μ) :=
  continuous_of_dominated
    (fun y => (chan_left y).aestronglyMeasurable)
    (fun y => Eventually.of_forall fun x => channel_bound x y)
    (integrable_const 1) (Eventually.of_forall chan_right)

private lemma channel_pos (x y : ℂ) : 0 < channel x y := by
  refine integral_exp_pos (Integrable.of_bound ?_ 1 ?_)
  · exact ((continuous_const.sub (phase_cont.mul continuous_const)).norm.pow 2).neg.rexp.aestronglyMeasurable
  · exact Eventually.of_forall fun _ => exp_bound _

private lemma mixture_pos (μ : Measure ℂ) [IsProbabilityMeasure μ] (y : ℂ) :
    0 < mixture μ y := by
  unfold mixture
  rw [integral_pos_iff_support_of_nonneg (fun x => channel_nonneg x y) (input_integrable μ y)]
  have hs : Function.support (fun x => channel x y) = univ := by
    ext x
    simp [Function.mem_support, (channel_pos x y).ne']
  simp [hs]

private lemma snd_joint (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    (joint μ).snd = volume.withDensity (fun y => ENNReal.ofReal (mixture μ y / π)) := by
  ext1 s hs
  rw [Measure.snd_apply hs, ← univ_prod, joint, withDensity_apply _ (MeasurableSet.univ.prod hs),
    setLIntegral_prod_symm _ density_meas.aemeasurable, withDensity_apply _ hs]
  apply lintegral_congr
  intro y
  rw [setLIntegral_univ]
  simp_rw [mixture, ENNReal.ofReal_div_of_pos Real.pi_pos, div_eq_mul_inv]
  rw [lintegral_mul_const _ (chan_left y).measurable.ennreal_ofReal,
    ofReal_integral_eq_lintegral_ofReal (input_integrable μ y)
      (Eventually.of_forall fun x => channel_nonneg x y)]

/- 利用处处为正的输出混合密度计算联合分布相对于边缘分布乘积的密度。 -/
private noncomputable def likelihood (μ : Measure ℂ) (z : ℂ × ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (channel z.1 z.2 / mixture μ z.2)

private lemma likelihood_meas (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    Measurable (likelihood μ) :=
  (channel_cont.measurable.div ((mixture_cont μ).measurable.comp measurable_snd)).ennreal_ofReal

private lemma joint_density (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    joint μ = (μ.prod (joint μ).snd).withDensity (likelihood μ) := by
  have hm := ((mixture_cont μ).div_const π).measurable.ennreal_ofReal
  have hm' : Measurable (fun z : ℂ × ℂ => ENNReal.ofReal (mixture μ z.2 / π)) :=
    hm.comp measurable_snd
  rw [snd_joint, prod_withDensity_right hm, ← withDensity_mul _ hm' (likelihood_meas μ)]
  unfold joint
  congr 1
  funext z
  rw [Pi.mul_apply]
  change ENNReal.ofReal (channel z.1 z.2 / π) =
    ENNReal.ofReal (mixture μ z.2 / π) * ENNReal.ofReal (channel z.1 z.2 / mixture μ z.2)
  have hp := mixture_pos μ z.2
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

private lemma kl_integral (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    mutualInfo μ =
      ∫⁻ z, ENNReal.ofReal (klFun (likelihood μ z).toReal) ∂μ.prod (joint μ).snd := by
  have := joint_prob μ
  let ν := μ.prod (joint μ).snd
  have hd : joint μ = ν.withDensity (likelihood μ) := joint_density μ
  have hac : joint μ ≪ ν := hd.symm ▸ withDensity_absolutelyContinuous ν (likelihood μ)
  have hr : (joint μ).rnDeriv ν =ᵐ[ν] likelihood μ := by
    exact (congrArg (fun m => m.rnDeriv ν) hd) ▸ Measure.rnDeriv_withDensity ν (likelihood_meas μ)
  rw [mutualInfo, fst_joint, klDiv_eq_lintegral_klFun_of_ac hac]
  apply lintegral_congr_ae
  filter_upwards [hr] with z hz
  rw [hz]

/- 固定输出先对输入积分。klFun 中的线性校正项抵消，剩下熵差。
这种积分次序避免相减两个可能发散的微分熵。 -/
private lemma kl_density_formula {m p : ℝ} (hm : 0 < m) (hp : 0 < p) :
    (m / π) * klFun (p / m) =
      (m - p * (Real.log m + 1) - Real.negMulLog p) / π := by
  rw [klFun_apply, Real.log_div hp.ne' hm.ne', Real.negMulLog_def]
  field_simp
  ring

private lemma kl_slice (μ : Measure ℂ) [IsProbabilityMeasure μ] (y : ℂ) :
    (∫⁻ x, ENNReal.ofReal (mixture μ y / π) *
      ENNReal.ofReal (klFun (likelihood μ (x, y)).toReal) ∂μ) =
    ENNReal.ofReal (infoGap μ (fun x => channel x y) / π) := by
  let m := mixture μ y
  have hm : 0 < m := mixture_pos μ y
  have h (x : ℂ) : 0 < channel x y := channel_pos x y
  have hkl (x : ℂ) :
      ENNReal.ofReal (mixture μ y / π) * ENNReal.ofReal (klFun (likelihood μ (x, y)).toReal) =
      ENNReal.ofReal ((m - channel x y * (Real.log m + 1) - Real.negMulLog (channel x y)) / π) := by
    change ENNReal.ofReal (m / π) *
      ENNReal.ofReal (klFun (ENNReal.ofReal (channel x y / m)).toReal) = _
    rw [ENNReal.toReal_ofReal (div_nonneg (h x).le hm.le), ← ENNReal.ofReal_mul (by positivity),
      kl_density_formula hm (h x)]
  have hf := (input_integrable μ y).mul_const (Real.log m + 1)
  have hg : Integrable (fun x => Real.negMulLog (channel x y)) μ :=
    Integrable.of_bound (Real.continuous_negMulLog.comp (chan_left y)).aestronglyMeasurable 1
      (Eventually.of_forall fun x => entropy_bound x y)
  have hsub : Integrable (fun x => m - channel x y * (Real.log m + 1)) μ :=
    (integrable_const m).sub hf
  have hi : Integrable (fun x =>
      (m - channel x y * (Real.log m + 1) - Real.negMulLog (channel x y)) / π) μ :=
    (hsub.sub hg).div_const π
  have hnn (x : ℂ) :
      0 ≤ (m - channel x y * (Real.log m + 1) - Real.negMulLog (channel x y)) / π := by
    rw [← kl_density_formula hm (h x)]
    exact mul_nonneg (by positivity) (klFun_nonneg (div_nonneg (h x).le hm.le))
  simp_rw [hkl]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hnn),
    integral_div, integral_sub hsub hg,
    integral_sub (integrable_const m) hf, integral_mul_const, integral_const,
    probReal_univ, one_smul]
  congr 1
  unfold infoGap
  dsimp only [m, mixture, Real.negMulLog_def]
  ring

private lemma info_as_gap (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    mutualInfo μ = ∫⁻ y : ℂ, ENNReal.ofReal (infoGap μ (fun x => channel x y) / π) := by
  have hm := ((mixture_cont μ).div_const π).measurable.ennreal_ofReal
  have hm' : Measurable (fun z : ℂ × ℂ => ENNReal.ofReal (mixture μ z.2 / π)) :=
    hm.comp measurable_snd
  have hk : Measurable (fun z => ENNReal.ofReal (klFun (likelihood μ z).toReal)) :=
    (measurable_klFun.comp (likelihood_meas μ).ennreal_toReal).ennreal_ofReal
  rw [kl_integral, snd_joint, prod_withDensity_right hm,
    lintegral_withDensity_eq_lintegral_mul _ hm' hk, lintegral_prod_symm' _ (hm'.mul hk)]
  exact lintegral_congr (kl_slice μ)

/- 从平面面积元转到 2r dr。积分中的角度因子 2π 抵消密度分母里的 π。 -/
private lemma polar_integral (g : ℝ → ℝ) (hg : Continuous g) :
    (∫⁻ y : ℂ, ENNReal.ofReal (g ‖y‖ / π)) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (2 * r * g r) := by
  rw [← Complex.lintegral_comp_polarCoord_symm, polarCoord_target]
  simp only [Complex.norm_polarCoord_symm, smul_eq_mul]
  rw [Measure.volume_eq_prod, setLIntegral_prod _ (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr' : 0 < r := hr
  dsimp only
  rw [abs_of_pos hr', setLIntegral_const, Real.volume_Ioo,
    mul_comm _ (ENNReal.ofReal (π - -π)), ← ENNReal.ofReal_mul hr'.le,
    ← ENNReal.ofReal_mul (by linarith [Real.pi_pos] : 0 ≤ π - -π)]
  congr 1
  field_simp
  ring

private lemma gap_map {α : Type} [MeasurableSpace α] (μ : Measure α)
    {f : α → ℂ} (hf : Measurable f) (y : ℂ) :
    infoGap (μ.map f) (fun x => channel x y) =
      infoGap μ (fun i => channel (f i) y) := by
  unfold infoGap
  rw [integral_map hf.aemeasurable (chan_left y).aestronglyMeasurable,
    integral_map (f := fun x => Real.negMulLog (channel x y)) hf.aemeasurable
      (Real.continuous_negMulLog.comp (chan_left y)).aestronglyMeasurable]

private lemma info_radial (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    mutualInfo μ =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (2 * r * infoGap μ (fun x => channel x r)) := by
  let g : ℝ → ℝ := fun r => infoGap μ (fun x => channel x r)
  have hg : Continuous g := (gap_cont μ).comp Complex.continuous_ofReal
  rw [info_as_gap μ, ← polar_integral g hg]
  apply lintegral_congr
  intro y
  have he : (fun x => channel x y) = (fun x => channel x (↑‖y‖)) := by
    ext x
    rw [channel_radial, channel_radial x (↑‖y‖), Complex.norm_of_nonneg (norm_nonneg _)]
  dsimp only [g]
  rw [he]

private noncomputable def symbol (n : ℕ) (i : Grid n) : ℂ := amplitude n i

private lemma symbol_norm (n : ℕ) (i : Grid n) : ‖symbol n i‖ = amplitude n i :=
  Complex.norm_of_nonneg (by unfold amplitude; positivity)

private lemma grid_info (n : ℕ) (p : Measure (Grid n)) [IsProbabilityMeasure p] :
    mutualInfo (p.map (symbol n)) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal
        (2 * r * infoGap p (fun i => radial (amplitude n i) r)) := by
  have hm := measurable_of_finite (symbol n)
  have := Measure.isProbabilityMeasure_map (μ := p) hm.aemeasurable
  rw [info_radial]
  apply lintegral_congr
  intro r
  rw [gap_map p hm]
  simp_rw [symbol, channel_real]

private lemma grid_power (n : ℕ) (p : Measure (Grid n)) :
    power (p.map (symbol n)) = ∫⁻ i, ENNReal.ofReal (amplitude n i ^ 2) ∂p := by
  unfold power
  rw [lintegral_map (by fun_prop) (measurable_of_finite _)]
  simp_rw [symbol_norm]

/- 量化时向下取整并截断，因此每个样本的功率都不会增加。
每个固定输入最终不再受截断影响。 -/
private def clipIndex (n k : ℕ) : Grid n :=
  ⟨min k ((n + 1) ^ 2), Nat.lt_succ_of_le (min_le_right _ _)⟩

private noncomputable def quantize (n : ℕ) (x : ℂ) : Grid n :=
  clipIndex n ⌊‖x‖ * ((n : ℝ) + 1)⌋₊

private lemma quantize_meas (n : ℕ) : Measurable (quantize n) :=
  (measurable_of_countable (clipIndex n)).comp
    (Nat.measurable_floor.comp (measurable_norm.mul measurable_const))

private lemma quantize_le (n : ℕ) (x : ℂ) : amplitude n (quantize n x) ≤ ‖x‖ := by
  unfold amplitude quantize clipIndex
  apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
  refine le_trans ?_ (Nat.floor_le (by positivity : 0 ≤ ‖x‖ * ((n : ℝ) + 1)))
  exact_mod_cast min_le_left _ _

private lemma quantize_limit (x : ℂ) :
    Tendsto (fun n => amplitude n (quantize n x)) atTop (𝓝 ‖x‖) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine ((tendsto_nat_floor_mul_div_atTop (norm_nonneg x)).comp ht).congr' ?_
  filter_upwards [ht.eventually (eventually_ge_atTop ‖x‖)] with n hn
  have hb : ⌊‖x‖ * ((n : ℝ) + 1)⌋₊ ≤ (n + 1) ^ 2 := by
    apply Nat.floor_le_of_le
    push_cast
    rw [sq]
    exact mul_le_mul_of_nonneg_right hn (by positivity)
  simp [amplitude, quantize, clipIndex, min_eq_left hb]

private noncomputable def discretize (n : ℕ) : ℂ → ℂ := symbol n ∘ quantize n

private lemma disc_meas (n : ℕ) : Measurable (discretize n) :=
  (measurable_of_finite (symbol n)).comp (quantize_meas n)

private lemma channel_limit (x y : ℂ) :
    Tendsto (fun n => channel (discretize n x) y) atTop (𝓝 (channel x y)) := by
  have he : channel x y = channel (↑‖x‖) y := by
    rw [channel_radial, channel_radial (↑‖x‖) y, Complex.norm_of_nonneg (norm_nonneg _)]
  rw [he]
  exact ((chan_left y).comp Complex.continuous_ofReal).continuousAt.tendsto.comp
    (quantize_limit x)

private lemma gap_limit (μ : Measure ℂ) [IsProbabilityMeasure μ] (y : ℂ) :
    Tendsto (fun n => infoGap (μ.map (discretize n)) (fun x => channel x y)) atTop
      (𝓝 (infoGap μ (fun x => channel x y))) := by
  simp_rw [gap_map μ (disc_meas _) y, infoGap]
  refine (Real.continuous_negMulLog.continuousAt.tendsto.comp ?_).sub ?_
  · refine tendsto_integral_of_dominated_convergence (fun _ => 1) ?_ (integrable_const _) ?_ ?_
    · exact fun n => ((chan_left y).measurable.comp (disc_meas n)).aestronglyMeasurable
    · exact fun n => Eventually.of_forall fun x => channel_bound _ _
    · exact Eventually.of_forall fun x => channel_limit x y
  · refine tendsto_integral_of_dominated_convergence (fun _ => 1) ?_ (integrable_const _) ?_ ?_
    · exact fun n => (Real.continuous_negMulLog.measurable.comp
        ((chan_left y).measurable.comp (disc_meas n))).aestronglyMeasurable
    · exact fun n => Eventually.of_forall fun x => entropy_bound _ _
    · exact Eventually.of_forall fun x =>
        Real.continuous_negMulLog.continuousAt.tendsto.comp (channel_limit x y)

/- 在每个输出点，条件密度和熵项都有统一常数界，可对输入用支配收敛。
对整个输出平面积分只需 Fatou 引理给出的下极限不等式。 -/
private lemma info_liminf (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    mutualInfo μ ≤ liminf (fun n => mutualInfo (μ.map (discretize n))) atTop := by
  let F : ℕ → ℂ → ℝ≥0∞ := fun n y =>
    ENNReal.ofReal (infoGap (μ.map (discretize n)) (fun x => channel x y) / π)
  have hm (n : ℕ) : Measurable (F n) := by
    have := Measure.isProbabilityMeasure_map (μ := μ) (disc_meas n).aemeasurable
    exact ((gap_cont (μ.map (discretize n))).div_const π).measurable.ennreal_ofReal
  have hμ (n : ℕ) : IsProbabilityMeasure (μ.map (discretize n)) :=
    Measure.isProbabilityMeasure_map (disc_meas n).aemeasurable
  simp_rw [info_as_gap]
  refine le_trans ?_ (lintegral_liminf_le (u := atTop) hm)
  apply lintegral_mono
  intro y
  exact (ENNReal.tendsto_ofReal ((gap_limit μ y).div_const π)).liminf_eq.ge

private noncomputable def unitCapacity (ρ : ℝ) : ℝ≥0∞ :=
  ⨆ (μ : Measure ℂ) (_ : IsProbabilityMeasure μ) (_ : power μ ≤ ENNReal.ofReal ρ),
    mutualInfo μ

/- 一方面每个网格分布都是允许的复输入，另一方面任意允许输入都能按上述方式量化。
这两个方向分别控制最优值的上极限和下极限。 -/
private lemma grid_le (ρ : ℝ) (n : ℕ) : gridCapacity ρ n ≤ unitCapacity ρ := by
  refine iSup_le fun p => iSup_le fun hp => iSup_le fun hb => ?_
  have hprob := Measure.isProbabilityMeasure_map (μ := p)
    (measurable_of_finite (symbol n)).aemeasurable
  refine le_iSup_of_le (p.map (symbol n)) (le_iSup_of_le hprob (le_iSup_of_le ?_ ?_))
  · rwa [grid_power]
  · exact (grid_info n p).ge

private lemma disc_le_grid {ρ : ℝ} (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hb : power μ ≤ ENNReal.ofReal ρ) (n : ℕ) :
    mutualInfo (μ.map (discretize n)) ≤ gridCapacity ρ n := by
  let p := μ.map (quantize n)
  have hp : IsProbabilityMeasure p := Measure.isProbabilityMeasure_map (quantize_meas n).aemeasurable
  have hcost : (∫⁻ i, ENNReal.ofReal (amplitude n i ^ 2) ∂p) ≤ ENNReal.ofReal ρ := by
    rw [show p = μ.map (quantize n) from rfl,
      lintegral_map (measurable_of_finite _) (quantize_meas n)]
    refine le_trans (lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_) hb
    exact pow_le_pow_left₀ (by unfold amplitude; positivity) (quantize_le n x) _
  refine le_iSup_of_le p (le_iSup_of_le hp (le_iSup_of_le hcost ?_))
  rw [← grid_info n p]
  unfold p
  rw [Measure.map_map (measurable_of_finite _) (quantize_meas n)]
  exact le_rfl

private lemma converge (ρ : ℝ) :
    Tendsto (gridCapacity ρ) atTop (𝓝 (unitCapacity ρ)) := by
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · refine iSup_le fun μ => iSup_le fun hp => iSup_le fun hb => ?_
    exact (info_liminf μ).trans (liminf_le_liminf (Eventually.of_forall (disc_le_grid μ hb)))
  · exact limsup_le_of_le (h := Eventually.of_forall (grid_le ρ))

private lemma normalized_power (μ : Measure ℂ) {N : ℝ} (hN : 0 < N) :
    power (μ.map (fun x => x / (Real.sqrt N : ℂ))) = power μ / ENNReal.ofReal N := by
  unfold power
  rw [lintegral_map (by fun_prop) (by fun_prop)]
  simp_rw [norm_div, Complex.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
    Real.sq_sqrt hN.le, ENNReal.ofReal_div_of_pos hN, div_eq_mul_inv]
  exact lintegral_mul_const _ (by fun_prop)

private lemma normalize (S : ℝ) {N : ℝ} (hN : 0 < N) :
    capacity S N = unitCapacity (S / N) := by
  have hm : Measurable (fun x : ℂ => x / (Real.sqrt N : ℂ)) := by fun_prop
  have hm' : Measurable (fun x : ℂ => x * (Real.sqrt N : ℂ)) := by fun_prop
  refine le_antisymm ?_ ?_
  · refine iSup_le fun μ => iSup_le fun hp => iSup_le fun hb => ?_
    have hprob := Measure.isProbabilityMeasure_map (μ := μ) hm.aemeasurable
    have hcost : power (μ.map (fun x => x / (Real.sqrt N : ℂ))) ≤ ENNReal.ofReal (S / N) := by
      rw [normalized_power μ hN, ENNReal.ofReal_div_of_pos hN]
      exact ENNReal.div_le_div_right hb _
    exact le_iSup_of_le _ (le_iSup_of_le hprob (le_iSup_of_le hcost le_rfl))
  · refine iSup_le fun μ => iSup_le fun hp => iSup_le fun hb => ?_
    let ν := μ.map (fun x => x * (Real.sqrt N : ℂ))
    have hprob : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hm'.aemeasurable
    have he : ν.map (fun x => x / (Real.sqrt N : ℂ)) = μ := by
      unfold ν
      rw [Measure.map_map hm hm']
      have hn : (Real.sqrt N : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hN).ne'
      simp [Function.comp_def, mul_div_cancel_right₀ _ hn]
    have hcost : power ν ≤ ENNReal.ofReal S := by
      rw [← he, normalized_power ν hN, ENNReal.ofReal_div_of_pos hN,
        ENNReal.div_le_iff (by positivity) ENNReal.ofReal_ne_top,
        ENNReal.div_mul_cancel (by positivity) ENNReal.ofReal_ne_top] at hb
      exact hb
    refine le_iSup_of_le ν (le_iSup_of_le hprob (le_iSup_of_le hcost ?_))
    rw [he]

/- 有限性。先用较宽的高斯密度控制加权二阶矩，再用指数函数的切线不等式
将输出熵控制在常数与输入平均功率的线性组合之下。 -/
private lemma gaussian_weight (y w : ℂ) :
    ‖y‖ ^ 2 * Real.exp (-(‖y - w‖ ^ 2)) ≤
      (4 + 2 * ‖w‖ ^ 2) * Real.exp (-(1 / 2) * ‖y - w‖ ^ 2) := by
  have hdist : ‖y‖ ≤ ‖y - w‖ + ‖w‖ := by
    simpa using norm_add_le (y - w) w
  have hs : ‖y‖ ^ 2 ≤ 2 * ‖y - w‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg y) hdist 2, sq_nonneg (‖y - w‖ - ‖w‖)]
  have he : 1 + ‖y - w‖ ^ 2 / 2 ≤ Real.exp (‖y - w‖ ^ 2 / 2) := by
    linarith [Real.add_one_le_exp (‖y - w‖ ^ 2 / 2)]
  have ht : (4 + 2 * ‖w‖ ^ 2) * Real.exp (‖y - w‖ ^ 2 / 2) ≥ ‖y‖ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 4 + 2 * ‖w‖ ^ 2),
      mul_nonneg (sq_nonneg ‖w‖) (sq_nonneg ‖y - w‖)]
  apply le_trans (mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le)
  rw [mul_assoc, ← Real.exp_add]
  exact le_of_eq (by ring_nf)

private lemma channel_moment (x : ℂ) :
    (∫⁻ y : ℂ, ENNReal.ofReal (‖y‖ ^ 2) * ENNReal.ofReal (channel x y)) ≤
      (4 + 2 * ENNReal.ofReal (‖x‖ ^ 2)) * ENNReal.ofReal (π / (1 / 2)) := by
  simp_rw [channel_lintegral, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [lintegral_lintegral_swap]
  · apply lintegral_le_const
    refine Eventually.of_forall fun θ => ?_
    let w := (AddCircle.toCircle θ : ℂ) * x
    have hn : ‖w‖ = ‖x‖ := by simp [w, Circle.norm_coe]
    calc
      _ ≤ ∫⁻ y : ℂ, ENNReal.ofReal (4 + 2 * ‖w‖ ^ 2) *
          ENNReal.ofReal (Real.exp (-(1 / 2) * ‖y - w‖ ^ 2)) := by
        apply lintegral_mono
        intro y
        dsimp only
        rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (gaussian_weight y w)
      _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          gaussian_integral w (by norm_num : (0 : ℝ) < 1 / 2), hn,
          ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_mul (by norm_num)]
        norm_num
  · exact (show Measurable (fun u : ℂ × AddCircle (2 * π) => ENNReal.ofReal (‖u.1‖ ^ 2)) by
      fun_prop).mul ((phase_joint x).measurable.ennreal_ofReal) |>.aemeasurable

private lemma entropy_majorant {m : ℝ} (hm : 0 ≤ m) (t : ℝ) :
    Real.negMulLog m ≤ Real.exp (-t) + t * m := by
  rcases hm.eq_or_lt with h | h
  · simp [← h, (Real.exp_pos _).le]
  have h₁ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t - Real.log m)) h.le
  rw [Real.exp_sub, Real.exp_log h, div_mul_cancel₀ _ h.ne'] at h₁
  unfold Real.negMulLog
  nlinarith

private lemma gap_majorant (μ : Measure ℂ) [IsProbabilityMeasure μ] (y : ℂ) :
    ENNReal.ofReal (infoGap μ (fun x => channel x y)) ≤
      ENNReal.ofReal (Real.exp (-(‖y‖ ^ 2))) +
      ∫⁻ x, ENNReal.ofReal (‖y‖ ^ 2) * ENNReal.ofReal (channel x y) ∂μ := by
  have hm : 0 ≤ ∫ x, channel x y ∂μ := integral_nonneg fun x => channel_nonneg x y
  have h : 0 ≤ ∫ x, Real.negMulLog (channel x y) ∂μ :=
    integral_nonneg fun x => Real.negMulLog_nonneg (channel_nonneg x y)
      ((le_abs_self _).trans (channel_bound x y))
  refine le_trans (ENNReal.ofReal_le_ofReal ((sub_le_self _ h).trans
    (entropy_majorant hm (‖y‖ ^ 2)))) ?_
  rw [ENNReal.ofReal_add (Real.exp_pos _).le (by positivity),
    ENNReal.ofReal_mul (sq_nonneg _), ofReal_integral_eq_lintegral_ofReal
      (input_integrable μ y) (Eventually.of_forall fun x => channel_nonneg x y),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

private lemma gap_integral_bound (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    (∫⁻ y : ℂ, ENNReal.ofReal (infoGap μ (fun x => channel x y))) ≤
      ENNReal.ofReal π + (4 + 2 * power μ) * ENNReal.ofReal (π / (1 / 2)) := by
  refine (lintegral_mono (gap_majorant μ)).trans ?_
  rw [lintegral_add_left (by fun_prop)]
  have he : (∫⁻ y : ℂ, ENNReal.ofReal (Real.exp (-(‖y‖ ^ 2)))) =
      ENNReal.ofReal π := by simpa using gaussian_integral 0 (b := 1) one_pos
  rw [he]
  refine add_le_add le_rfl ?_
  have hj : Measurable (fun u : ℂ × ℂ =>
      ENNReal.ofReal (‖u.1‖ ^ 2) * ENNReal.ofReal (channel u.2 u.1)) :=
    (show Measurable (fun u : ℂ × ℂ => ENNReal.ofReal (‖u.1‖ ^ 2)) by fun_prop).mul
      (channel_cont.comp continuous_swap).measurable.ennreal_ofReal
  rw [lintegral_lintegral_swap hj.aemeasurable]
  refine (lintegral_mono (fun x => channel_moment x)).trans ?_
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const,
    lintegral_const, measure_univ, mul_one, lintegral_const_mul _ (by fun_prop)]
  exact le_rfl

private lemma unit_finite (ρ : ℝ) : unitCapacity ρ < ∞ := by
  refine lt_of_le_of_lt (b := (ENNReal.ofReal π +
    (4 + 2 * ENNReal.ofReal ρ) * ENNReal.ofReal (π / (1 / 2))) / ENNReal.ofReal π) ?_
    (ENNReal.div_lt_top (by finiteness) (by positivity))
  refine iSup_le fun μ => iSup_le fun hp => iSup_le fun hb => ?_
  rw [info_as_gap]
  simp_rw [ENNReal.ofReal_div_of_pos Real.pi_pos, div_eq_mul_inv]
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr (by positivity))]
  apply mul_le_mul_left
  refine (gap_integral_bound μ).trans ?_
  gcongr
  exact le_of_eq (by simp [div_eq_mul_inv])

/- 零功率迫使输入几乎处处为零。正功率时，两个不同幅度在输出原点处的密度不同，
严格凹性和连续性给出严格正的互信息。 -/
private lemma zero_capacity : unitCapacity 0 = 0 := by
  refine le_bot_iff.mp (iSup_le fun μ => iSup_le fun hp => iSup_le fun hb => ?_)
  have h0 : power μ = 0 := le_bot_iff.mp (by simpa using hb)
  have ha : ∀ᵐ x ∂μ, x = (0 : ℂ) := by
    have hz := (lintegral_eq_zero_iff (f := fun x : ℂ => ENNReal.ofReal (‖x‖ ^ 2))
      (by fun_prop)).mp h0
    filter_upwards [hz] with x hx
    have hsq : ‖x‖ ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.mp hx
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg x])
  rw [info_as_gap]
  have he (f : ℂ → ℝ) : (∫ x, f x ∂μ) = f 0 :=
    integral_eq_const (ha.mono fun x hx => congrArg f hx)
  simp [infoGap, he]

private noncomputable def twoPoint (a : ℂ) : Measure ℂ :=
  (1 / 2 : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac a)

private lemma twoPoint_prob (a : ℂ) : IsProbabilityMeasure (twoPoint a) := by
  constructor
  simp only [twoPoint, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul,
    mul_add, mul_one, ENNReal.add_halves]

private lemma twoPoint_cost (a : ℂ) : power (twoPoint a) ≤ ENNReal.ofReal (‖a‖ ^ 2) := by
  simp only [power, twoPoint, lintegral_smul_measure, lintegral_add_measure,
    lintegral_dirac, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, ENNReal.ofReal_zero, zero_add, smul_eq_mul]
  rw [mul_comm, ← mul_div_assoc, mul_one]
  exact ENNReal.half_le_self

private lemma twoPoint_mean (a : ℂ) (f : ℂ → ℝ) :
    (∫ x, f x ∂twoPoint a) = (1 / 2 : ℝ) • f 0 + (1 / 2 : ℝ) • f a := by
  rw [twoPoint, integral_smul_measure,
    integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, integral_dirac, smul_add]
  norm_num

private lemma twoPoint_info {a : ℂ} (ha : a ≠ 0) : 0 < mutualInfo (twoPoint a) := by
  have := twoPoint_prob a
  have h0 (x : ℂ) : channel x 0 = Real.exp (-(‖x‖ ^ 2)) := by
    simp [channel, Circle.norm_coe]
  have hne : channel 0 0 ≠ channel a 0 := by
    rw [h0, h0]
    exact Real.exp_injective.ne (by simp [ha])
  have hgap : 0 < infoGap (twoPoint a) (fun x => channel x 0) := by
    unfold infoGap
    rw [twoPoint_mean, twoPoint_mean]
    exact sub_pos.mpr (Real.strictConcaveOn_negMulLog.2
      (channel_nonneg 0 0) (channel_nonneg a 0) hne (by norm_num) (by norm_num) (by norm_num))
  have hc : Continuous (fun y => ENNReal.ofReal
      (infoGap (twoPoint a) (fun x => channel x y) / π)) :=
    ENNReal.continuous_ofReal.comp ((gap_cont (twoPoint a)).div_const π)
  rw [info_as_gap, pos_iff_ne_zero, Ne, lintegral_eq_zero_iff hc.measurable,
    hc.ae_eq_iff_eq (μ := volume) continuous_zero]
  intro he
  exact (ENNReal.ofReal_pos.mpr (div_pos hgap Real.pi_pos)).ne' (congrFun he 0)

private lemma capacity_zero_iff {S N : ℝ} (hS : 0 ≤ S) (hN : 0 < N) :
    unitCapacity (S / N) = 0 ↔ S = 0 := by
  rcases hS.eq_or_lt with h | h
  · simp [← h, zero_capacity]
  have hρ := div_pos h hN
  let a : ℂ := Real.sqrt (S / N)
  have ha : a ≠ 0 := by unfold a; exact_mod_cast (Real.sqrt_pos.2 hρ).ne'
  have hb : power (twoPoint a) ≤ ENNReal.ofReal (S / N) := by
    refine (twoPoint_cost a).trans ?_
    rw [show ‖a‖ = Real.sqrt (S / N) from Complex.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt hρ.le]
  have hp : 0 < unitCapacity (S / N) := (twoPoint_info ha).trans_le
    (le_iSup_of_le (twoPoint a) (le_iSup_of_le (twoPoint_prob a) (le_iSup_of_le hb le_rfl)))
  simp [hp.ne', h.ne']

end OMA.S_mo_223312_c2

open OMA.S_mo_223312_c2

theorem OMA.solution : type_of% @OMA.S_mo_223312_c2.main := by
  intro S N hS hN
  rw [normalize S hN]
  exact ⟨unit_finite _, capacity_zero_iff hS hN, converge _⟩


