import OMAStatements.S_mo_242862_c2

open MeasureTheory Real Complex OMA.S_mo_242862_c2
open scoped Real RealInnerProductSpace FourierTransform SchwartzMap ContDiff

noncomputable section

namespace Decay

variable {m : ℕ}

def coeff (s : ℝ) : ℂ := 1 + 2 * π * s * I

@[simp] lemma coeff_re (s : ℝ) : (coeff s).re = 1 := by simp [coeff]

lemma coeff_dom (s : ℝ) : |s| ≤ ‖coeff s‖ := by
  have h := Complex.abs_im_le_norm (coeff s)
  have he : (coeff s).im = 2 * π * s := by simp [coeff]
  rw [he, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)] at h
  exact le_trans (le_mul_of_one_le_left (abs_nonneg s) (by linarith [pi_gt_three])) h

/-- 把每一块的振荡相位乘以实高斯因子，以便应用复高斯的 Fourier 变换公式。 -/
def packet (u : Block m) (s : ℝ) (x : Block m) : ℂ :=
  cexp (-coeff s * ‖x‖ ^ 2 + 2 * π * I * ⟪-u, x⟫)

def K (m : ℕ) : ℝ := π ^ m * (m.factorial : ℝ) * Real.exp 3

lemma K_pos (m : ℕ) : 0 < K m := by unfold K; positivity

lemma packet_norm (u : Block m) (s : ℝ) (w : Block m) :
    ‖𝓕 (packet u s) w‖ =
      (π / ‖coeff s‖) ^ m * Real.exp (-(π * ‖-u - w‖ / ‖coeff s‖) ^ 2) := by
  unfold packet
  rw [fourier_gaussian_innerProductSpace' (b := coeff s) (by simp)]
  have hd : (Module.finrank ℝ (Block m) : ℂ) / 2 = (m : ℂ) := by
    simp [Block]
  rw [hd, Complex.cpow_natCast, norm_mul, norm_pow, norm_div, Complex.norm_real,
    Real.norm_of_nonneg pi_pos.le, Complex.norm_exp]
  congr 2
  rw [Complex.div_re, Complex.normSq_eq_norm_sq, coeff_re]
  simp only [← ofReal_pow, ← ofReal_neg, ← ofReal_mul, ofReal_re, ofReal_im]
  ring

lemma poly_exp (X : ℝ) (hX : 0 ≤ X) (m : ℕ) :
    (3 + X) ^ m * Real.exp (-X) ≤ (m.factorial : ℝ) * Real.exp 3 := by
  have h := (div_le_iff₀ (by positivity : 0 < (m.factorial : ℝ))).mp
    (Real.pow_div_factorial_le_exp (3 + X) (by positivity) m)
  calc
    _ ≤ Real.exp (3 + X) * (m.factorial : ℝ) * Real.exp (-X) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by rw [mul_comm (Real.exp (3 + X)), mul_assoc, ← Real.exp_add]; ring_nf

lemma weight_bound (u w : Block m) (s : ℝ) :
    (1 + ‖u‖ + |s|) * (π / ‖coeff s‖) ≤
      π * (1 + ‖w‖) * (3 + (π * ‖-u - w‖ / ‖coeff s‖) ^ 2) := by
  let R := ‖coeff s‖
  let q := π * ‖-u - w‖ / R
  have hR : 1 ≤ R := by simpa [R] using Complex.re_le_norm (coeff s)
  have hp : 0 < R := by linarith
  have hq : ‖-u - w‖ ≤ (1 + q ^ 2) * R := by
    apply (div_le_iff₀ hp).mp
    have h : ‖-u - w‖ / R ≤ q := by
      exact div_le_div_of_nonneg_right
        (le_mul_of_one_le_left (norm_nonneg _) (by linarith [pi_gt_three])) hp.le
    nlinarith [sq_nonneg (q - 1)]
  have hu : ‖u‖ ≤ ‖-u - w‖ + ‖w‖ := by
    simpa only [sub_add_cancel, norm_neg] using norm_add_le (-u - w) w
  have hw : ‖w‖ ≤ ‖w‖ * (3 + q ^ 2) * R :=
    (le_mul_of_one_le_right (norm_nonneg _) (by nlinarith [sq_nonneg q] : 1 ≤ 3 + q ^ 2)).trans
      (le_mul_of_one_le_right (by positivity) hR)
  have h : 1 + ‖u‖ + |s| ≤ (1 + ‖w‖) * (3 + q ^ 2) * R := by
    have hs : |s| ≤ R := coeff_dom s
    linarith
  rw [← mul_div_assoc, div_le_iff₀ hp]
  exact (mul_le_mul_of_nonneg_right h pi_pos.le).trans_eq (by unfold q R; ring)

lemma packet_bound (u : Block m) (s : ℝ) (w : Block m) :
    ‖𝓕 (packet u s) w‖ * (1 + ‖u‖ + |s|) ^ m ≤ K m * (1 + ‖w‖) ^ m := by
  rw [packet_norm]
  let X := (π * ‖-u - w‖ / ‖coeff s‖) ^ 2
  calc
    _ = ((1 + ‖u‖ + |s|) * (π / ‖coeff s‖)) ^ m * Real.exp (-X) := by
      unfold X; rw [mul_pow]; ring
    _ ≤ (π * (1 + ‖w‖) * (3 + X)) ^ m * Real.exp (-X) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (weight_bound u w s) m)
        (by positivity)
    _ = (π * (1 + ‖w‖)) ^ m * ((3 + X) ^ m * Real.exp (-X)) := by
      rw [mul_pow (π * _), mul_assoc]
    _ ≤ (π * (1 + ‖w‖)) ^ m * ((m.factorial : ℝ) * Real.exp 3) :=
      mul_le_mul_of_nonneg_left (poly_exp X (sq_nonneg _) m) (by positivity)
    _ = _ := by unfold K; rw [mul_pow]; ring

def pairPacket (u : Block m) (s : ℝ) (v : Block m) (t : ℝ) (z : Parameters m) : ℂ :=
  packet u s z.fst * packet v t z.snd

lemma pair_fourier (u : Block m) (s : ℝ) (v : Block m) (t : ℝ) (w : Parameters m) :
    𝓕 (pairPacket u s v t) w = 𝓕 (packet u s) w.fst * 𝓕 (packet v t) w.snd := by
  rw [Real.fourier_eq', Real.fourier_eq', Real.fourier_eq',
    ← (WithLp.volume_preserving_toLp (Block m) (Block m)).integral_comp
      (MeasurableEquiv.toLp 2 _).measurableEmbedding,
    ← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with z
  simp only [pairPacket, WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd,
    WithLp.toLp_fst, WithLp.toLp_snd, smul_eq_mul, mul_add, ofReal_add, add_mul, Complex.exp_add]
  ring

lemma pair_integrable (u : Block m) (s : ℝ) (v : Block m) (t : ℝ) :
    Integrable (pairPacket u s v t) := by
  have hp (a : Block m) (b : ℝ) : Integrable (packet a b) :=
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (b := coeff b) (by simp)
      (2 * π * I) (-a)
  rw [← (WithLp.volume_preserving_toLp (Block m) (Block m)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  exact (hp u s).mul_prod (hp v t)

lemma pair_bound (u : Block m) (s : ℝ) (v : Block m) (t : ℝ) (w : Parameters m) :
    ‖𝓕 (pairPacket u s v t) w‖ * ((1 + ‖u‖ + |s|) ^ m * (1 + ‖v‖ + |t|) ^ m) ≤
      (K m) ^ 2 * (1 + ‖w‖) ^ (2 * m) := by
  have hK := K_pos m
  rw [pair_fourier, norm_mul, mul_mul_mul_comm]
  have h₁ := (packet_bound u s w.fst).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (add_le_add_right (WithLp.norm_fst_le _ w) 1) m) hK.le)
  have h₂ := (packet_bound v t w.snd).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (add_le_add_right (WithLp.norm_snd_le _ w) 1) m) hK.le)
  exact (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq (by
    rw [pow_mul', ← mul_pow, sq])

/-- 在紧支撑截断内抵消两个高斯因子，所得振幅仍是 Schwartz 函数。 -/
def amplitude (a : Parameters m → ℝ) (z : Parameters m) : ℂ :=
  ((a z * areaFactor z.fst * areaFactor z.snd : ℝ) : ℂ) * cexp ((‖z‖ : ℂ) ^ 2)

lemma amplitude_smooth (a : Parameters m → ℝ) (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (amplitude a) := by
  have hf : ContDiff ℝ ∞ (fun z : Parameters m => z.fst) :=
    (WithLp.fstL 2 ℝ (Block m) (Block m)).contDiff
  have hg : ContDiff ℝ ∞ (fun z : Parameters m => z.snd) :=
    (WithLp.sndL 2 ℝ (Block m) (Block m)).contDiff
  have hJ : ContDiff ℝ ∞ (areaFactor (m := m)) :=
    (contDiff_const.add (contDiff_const.mul (contDiff_id.norm_sq ℝ))).sqrt
      (fun x => by dsimp; positivity)
  unfold amplitude
  simp_rw [← Complex.ofReal_pow]
  exact (Complex.ofRealCLM.contDiff.comp ((ha.mul (hJ.comp hf)).mul (hJ.comp hg))).mul
    (Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.comp (contDiff_id.norm_sq ℝ)))

lemma amplitude_compact (a : Parameters m → ℝ) (ha : HasCompactSupport a) :
    HasCompactSupport (amplitude a) := by
  apply HasCompactSupport.of_support_subset_isCompact (K := tsupport a) ha
  intro z hz
  apply subset_tsupport a
  change a z ≠ 0
  intro h
  exact hz (by simp [amplitude, h])

lemma split_surface (a : Parameters m → ℝ) (u : Block m) (s : ℝ) (v : Block m) (t : ℝ) :
    surfaceFT a u s v t = ∫ z, amplitude a z * pairPacket u s v t z := by
  unfold surfaceFT
  apply integral_congr_ae
  filter_upwards with z
  unfold amplitude pairPacket packet coeff
  conv_rhs => rw [mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  rw [← Complex.ofReal_pow ‖z‖, WithLp.prod_norm_sq_eq_of_L2]
  simp only [inner_neg_left,
    ofReal_add, ofReal_mul, ofReal_neg, ofReal_pow]
  ring

/-- 将 Fourier 变换移到高斯因子一侧，使任意截断只贡献一个与频率无关的积分。 -/
lemma transfer (f : 𝓢(Parameters m, ℂ)) (u : Block m) (s : ℝ) (v : Block m) (t : ℝ) :
    (∫ z, f z * pairPacket u s v t z) =
      ∫ w, (𝓕⁻ f) w * 𝓕 (pairPacket u s v t) w := by
  have h : (∫ z, 𝓕 (𝓕⁻ f : 𝓢(Parameters m, ℂ)) z * pairPacket u s v t z) =
      ∫ w, (𝓕⁻ f) w * 𝓕 (pairPacket u s v t) w := by
    simpa only [flip_innerₗ, smul_eq_mul] using!
      VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ (Parameters m))
      Real.continuous_fourierChar continuous_inner ((𝓕⁻ f).integrable (μ := volume)) (pair_integrable u s v t)
  rw [FourierTransform.fourier_fourierInv_eq] at h
  exact h

lemma moment (g : 𝓢(Parameters m, ℂ)) (n : ℕ) :
    Integrable (fun w => (1 + ‖w‖) ^ n * ‖g w‖) := by
  have h := (g.integrable.norm.add (g.integrable_pow_mul volume n)).const_mul
    ((2 : ℝ) ^ (n - 1))
  refine h.mono (by fun_prop) ?_
  filter_upwards with w
  simp only [Pi.add_apply, Real.norm_of_nonneg (by positivity : 0 ≤ (1 + ‖w‖) ^ n * ‖g w‖)]
  refine le_trans ?_ (le_abs_self _)
  have hw := mul_le_mul_of_nonneg_right (add_pow_le (zero_le_one' ℝ) (norm_nonneg w) n)
    (norm_nonneg (g w))
  simpa only [one_pow, mul_assoc, add_mul, one_mul] using hw

end Decay

open Decay

theorem OMA.solution : type_of% @OMA.S_mo_242862_c2.main := by
  intro m _ a ha hc
  let f := (amplitude_compact a hc).toSchwartzMap (amplitude_smooth a ha)
  let g := 𝓕⁻ f
  let B := fun w : Parameters m => (K m) ^ 2 * ((1 + ‖w‖) ^ (2 * m) * ‖g w‖)
  have hB : Integrable B := (moment g (2 * m)).const_mul _
  refine ⟨|∫ w, B w| + 1, by positivity, ?_⟩
  intro u s v t
  let D := (1 + ‖u‖ + |s|) ^ m * (1 + ‖v‖ + |t|) ^ m
  have hD : 0 < D := by unfold D; positivity
  have h : ‖surfaceFT a u s v t‖ ≤ (|∫ w, B w| + 1) / D := by
    rw [split_surface]
    change ‖∫ z, f z * pairPacket u s v t z‖ ≤ _ / D
    rw [transfer]
    calc
      _ ≤ ∫ w, B w / D := by
        apply norm_integral_le_of_norm_le (hB.div_const D)
        filter_upwards with w
        rw [norm_mul, le_div_iff₀ hD, mul_assoc]
        exact (mul_le_mul_of_nonneg_left (pair_bound u s v t w) (norm_nonneg (g w))).trans_eq
          (by unfold B; ring)
      _ ≤ _ := by
        rw [integral_div]
        exact div_le_div_of_nonneg_right (by linarith [le_abs_self (∫ w, B w)]) hD.le
  refine ⟨h, ?_⟩
  have hsum : (1 + ‖u‖ + |s| + ‖v‖ + |t|) ^ m ≤ D := by
    unfold D
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    linarith [mul_nonneg (show 0 ≤ ‖u‖ + |s| by positivity)
      (show 0 ≤ ‖v‖ + |t| by positivity)]
  rw [pow_mul', ← div_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h.trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hsum)) 2

end
