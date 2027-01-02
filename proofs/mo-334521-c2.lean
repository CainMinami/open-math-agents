import OMAStatements.S_mo_334521_c2

open MeasureTheory Real FourierTransform SchwartzMap OMA.S_mo_334521_c2
open scoped ContDiff RealInnerProductSpace SchwartzMap LineDeriv

noncomputable section
namespace OscEstimate

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private def wave {p : V → ℂ} (hp : ContDiff ℝ ∞ p)
    {a : V → ℂ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (l : ℝ) : 𝓢(V, ℂ) :=
  (hc.mul_left (f := fun y => Complex.exp (l * p y))).toSchwartzMap
    ((contDiff_const.mul hp).cexp.mul ha)

private lemma wave_apply {p a : V → ℂ} (hp : ContDiff ℝ ∞ p)
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (l : ℝ) (y : V) :
    wave hp ha hc l y = Complex.exp (l * p y) * a y := rfl

private lemma deriv_split {p a : V → ℂ} (hp : ContDiff ℝ ∞ p)
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (v : V) :
    ∃ (b d : V → ℂ) (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b)
        (hd : ContDiff ℝ ∞ d) (hdc : HasCompactSupport d),
      ∀ l : ℝ, ∂_{v} (wave hp ha hc l) =
        wave hp hb hbc l + (l : ℂ) • wave hp hd hdc l := by
  let b := fun y => fderiv ℝ a y v
  let d := fun y => fderiv ℝ p y v * a y
  have hb : ContDiff ℝ ∞ b :=
    (ha.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hbc : HasCompactSupport b :=
    (hc.fderiv ℝ).comp_left (g := fun L : V →L[ℝ] ℂ => L v) rfl
  have hd : ContDiff ℝ ∞ d :=
    ((hp.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).mul ha
  have hdc : HasCompactSupport d := hc.mul_left (f := fun y => fderiv ℝ p y v)
  refine ⟨b, d, hb, hbc, hd, hdc, fun l => ?_⟩
  ext1 y
  rw [lineDerivOp_apply_eq_fderiv]
  have hh := (((hp.differentiable (by simp) y).hasFDerivAt.const_mul
    (l : ℂ)).cexp.mul (ha.differentiable (by simp) y).hasFDerivAt).fderiv
  change fderiv ℝ ((fun z => Complex.exp (l * p z)) * a) y v = _
  rw [hh]
  simp [wave_apply, b, d]
  ring

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

private lemma freq_deriv (g : 𝓢(V, ℂ)) (v x : V) :
    ‖𝓕 (∂_{v} g) x‖ = 2 * π * (‖⟪x, v⟫‖ * ‖𝓕 g x‖) := by
  have ht : (inner ℝ · v).HasTemperateGrowth := ((innerSL ℝ).flip v).hasTemperateGrowth
  rw [fourier_lineDerivOp_eq]
  simp [ht, abs_of_pos Real.pi_pos]

private def BoundedIntegral (F : ℝ → V → ℝ) : Prop :=
  ∃ C : ℝ, ∀ l, Integrable (F l) ∧ (∫ x, F l x) ≤ C

private lemma BoundedIntegral.add {F G : ℝ → V → ℝ} (hf : BoundedIntegral F)
    (hg : BoundedIntegral G) : BoundedIntegral (fun l x => F l x + G l x) := by
  obtain ⟨A, ha⟩ := hf
  obtain ⟨B, hb⟩ := hg
  refine ⟨A + B, fun l => ⟨(ha l).1.add (hb l).1, ?_⟩⟩
  rw [integral_add (ha l).1 (hb l).1]
  exact add_le_add (ha l).2 (hb l).2

private lemma BoundedIntegral.scale {F : ℝ → V → ℝ} (hf : BoundedIntegral F)
    (r : ℝ) (hr : 0 ≤ r) : BoundedIntegral (fun l x => r * F l x) := by
  obtain ⟨A, ha⟩ := hf
  refine ⟨r * A, fun l => ⟨(ha l).1.const_mul r, ?_⟩⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (ha l).2 hr

private lemma bounded_sum {ι : Type} [Fintype ι] (F : ι → ℝ → V → ℝ)
    (hf : ∀ i, BoundedIntegral (F i)) :
    BoundedIntegral (fun l x => ∑ i, F i l x) := by
  unfold BoundedIntegral at hf
  choose A ha using hf
  refine ⟨∑ i, A i, fun l => ⟨integrable_finsetSum _ (fun i _ => (ha i l).1), ?_⟩⟩
  rw [integral_finsetSum _ (fun i _ => (ha i l).1)]
  exact Finset.sum_le_sum fun i _ => (ha i l).2

private lemma BoundedIntegral.mono {F G : ℝ → V → ℝ} (hf : BoundedIntegral F)
    (hg : ∀ l, Continuous (G l)) (h0 : ∀ l x, 0 ≤ G l x) (h : ∀ l x, G l x ≤ F l x) :
    BoundedIntegral G := by
  obtain ⟨A, ha⟩ := hf
  refine ⟨A, fun l => ?_⟩
  have hi := (ha l).1.mono' (hg l).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (h0 l x)]; exact h l x)
  exact ⟨hi, (integral_mono hi (ha l).1 (h l)).trans (ha l).2⟩

private def zoom (l : ℝ) (x : V) := (1 + |l|)⁻¹ • x

private lemma coord_bound (g b d : 𝓢(V, ℂ)) (l : ℝ) (v x : V)
    (h : ∂_{v} g = b + (l : ℂ) • d) :
    ‖⟪zoom l x, v⟫‖ ^ 2 * ‖𝓕 g x‖ ^ 2 ≤
      2 * (‖𝓕 b x‖ ^ 2 + ‖𝓕 d x‖ ^ 2) := by
  have h₁ : ‖⟪x, v⟫‖ * ‖𝓕 g x‖ ≤ (1 + |l|) * (‖𝓕 b x‖ + ‖𝓕 d x‖) := by
    calc
      _ ≤ 2 * π * (‖⟪x, v⟫‖ * ‖𝓕 g x‖) :=
        le_mul_of_one_le_left (by positivity) (by linarith [pi_gt_three])
      _ = ‖𝓕 (∂_{v} g) x‖ := (freq_deriv g v x).symm
      _ ≤ _ := by
        rw [h, FourierAdd.fourier_add, FourierSMul.fourier_smul, add_apply, smul_apply]
        apply (norm_add_le _ _).trans
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        nlinarith [mul_nonneg (abs_nonneg l) (norm_nonneg (𝓕 b x)), norm_nonneg (𝓕 d x)]
  have h₂ : ‖⟪zoom l x, v⟫‖ * ‖𝓕 g x‖ ≤ ‖𝓕 b x‖ + ‖𝓕 d x‖ := by
    rw [zoom, real_inner_smul_left, norm_mul, Real.norm_of_nonneg (by positivity),
      mul_assoc, inv_mul_le_iff₀ (by positivity)]
    exact h₁
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) h₂ 2).trans
    (by nlinarith [sq_nonneg (‖𝓕 b x‖ - ‖𝓕 d x‖)])

private def energy (k : ℕ) (g : ℝ → 𝓢(V, ℂ)) (l : ℝ) (x : V) :=
  (1 + ‖zoom l x‖) ^ k * ‖𝓕 (g l) x‖ ^ 2

private lemma energy_cont (k : ℕ) (g : ℝ → 𝓢(V, ℂ)) (l : ℝ) :
    Continuous (energy k g l) := by
  unfold energy zoom
  have hh := (𝓕 (g l)).continuous
  fun_prop

private lemma sq_int (g : 𝓢(V, ℂ)) : Integrable (fun x => ‖g x‖ ^ 2) :=
  (g.memLp (↑(2 : ℕ)) volume).integrable_norm_pow (by decide)

/- 每增加一次频率权重，就以一阶导数控制各坐标的贡献。
   相位求导产生的系数 l 被频率缩放中的 1 + |l| 吸收。 -/
private lemma moment {p : V → ℂ} (hp : ContDiff ℝ ∞ p)
    (hu : ∀ (l : ℝ) y, ‖Complex.exp (l * p y)‖ = 1) (k : ℕ)
    {a : V → ℂ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) :
    BoundedIntegral (energy k (wave hp ha hc)) := by
  induction k generalizing a with
  | zero =>
    refine ⟨∫ y, ‖a y‖ ^ 2, fun l => ?_⟩
    unfold energy
    simp only [pow_zero, one_mul, integral_norm_sq_fourier]
    refine ⟨sq_int (𝓕 (wave hp ha hc l)), le_of_eq ?_⟩
    simp only [wave_apply, norm_mul, hu, one_mul]
  | succ k ih =>
    let g := wave hp ha hc
    let Q := fun (v : V) (l : ℝ) (x : V) => ‖⟪zoom l x, v⟫‖ ^ 2 * energy k g l x
    have hQ (v : V) : BoundedIntegral (Q v) := by
      obtain ⟨b, d, hb, hbc, hd, hdc, h⟩ := deriv_split hp ha hc v
      apply (((ih hb hbc).add (ih hd hdc)).scale 2 (by norm_num)).mono
      · intro l
        exact (show Continuous (fun x => ‖⟪zoom l x, v⟫‖ ^ 2) by unfold zoom; fun_prop).mul
          (energy_cont k g l)
      · intro l x
        unfold Q energy
        positivity
      · intro l x
        have hle := coord_bound (g l) _ _ l v x (h l)
        dsimp only [Q, energy]
        rw [mul_left_comm, ← mul_add, mul_left_comm (2 : ℝ)]
        exact mul_le_mul_of_nonneg_left hle (by positivity)
    let e := stdOrthonormalBasis ℝ V
    have hs := bounded_sum (fun i => Q (e i)) (fun i => hQ (e i))
    apply (((ih ha hc).scale 2 (by norm_num)).add hs).mono
    · exact energy_cont _ _
    · intro l x
      unfold energy
      positivity
    · intro l x
      dsimp only [Q, energy, g]
      rw [← Finset.sum_mul, e.sum_sq_norm_inner_left, pow_succ]
      have hz : 1 + ‖zoom l x‖ ≤ 2 + ‖zoom l x‖ ^ 2 := by
        nlinarith [sq_nonneg (‖zoom l x‖ - 1)]
      rw [mul_right_comm, ← add_mul, mul_comm _ (1 + ‖zoom l x‖)]
      exact mul_le_mul_of_nonneg_right hz (by positivity)

private lemma basic_bound (u w t : ℝ) (hw : 0 < w) (ht : 0 < t) :
    u ≤ t⁻¹ * w⁻¹ + t * (w * u ^ 2) := by
  apply (mul_le_mul_iff_right₀ (show 0 < t * w by positivity)).mp
  rw [mul_add, ← mul_inv, mul_inv_cancel₀ (by positivity)]
  nlinarith only [sq_nonneg (t * w * u - 1/2)]

private lemma l1_estimate (g : ℝ → 𝓢(V, ℂ)) (hg : ∀ k, BoundedIntegral (energy k g)) :
    ∃ C : ℝ, 0 < C ∧ ∀ l : ℝ,
      (∫ x, ‖𝓕 (g l) x‖) ≤ C * √((1 + |l|) ^ Module.finrank ℝ V) := by
  let k := Module.finrank ℝ V + 1
  let W := fun x : V => ((1 + ‖x‖) ^ k)⁻¹
  have hW : Integrable W := by
    have hi : Integrable (fun x : V => (1 + ‖x‖) ^ (-(k : ℝ))) :=
      integrable_one_add_norm (by unfold k; norm_num)
    convert hi using 1
    funext x
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  obtain ⟨B, hB⟩ := hg k
  let A := ∫ x, W x
  refine ⟨|A + B| + 1, by positivity, fun l => ?_⟩
  let R := 1 + |l|
  let t := √(R ^ Module.finrank ℝ V)
  have hR : 0 < R := by unfold R; positivity
  have ht : 0 < t := by unfold t; positivity
  have hZ : Integrable (fun x : V => W (zoom l x)) :=
    hW.comp_smul (inv_ne_zero hR.ne')
  have hZ' : (∫ x : V, W (zoom l x)) = t ^ 2 * A := by
    have hs := Measure.integral_comp_inv_smul volume W R
    rw [abs_of_pos (pow_pos hR _), smul_eq_mul] at hs
    unfold t
    rw [Real.sq_sqrt (by positivity)]
    exact hs
  calc
    _ ≤ ∫ x, (t⁻¹ * W (zoom l x) + t * energy k g l x) := by
      apply integral_mono (𝓕 (g l)).integrable.norm
        ((hZ.const_mul _).add ((hB l).1.const_mul _))
      intro x
      exact basic_bound _ ((1 + ‖zoom l x‖) ^ k) t (by positivity) ht
    _ = (A + B) * t + t * ((∫ x, energy k g l x) - B) := by
      rw [integral_add (hZ.const_mul _) ((hB l).1.const_mul _),
        integral_const_mul, integral_const_mul, hZ']
      field_simp
      ring
    _ ≤ (|A + B| + 1) * t := by
      have hb := mul_nonpos_of_nonneg_of_nonpos ht.le (sub_nonpos.mpr (hB l).2)
      exact (add_le_of_nonpos_right hb).trans (mul_le_mul_of_nonneg_right
        (by linarith [le_abs_self (A + B)]) ht.le)

private lemma inversion_bound (g : 𝓢(V, ℂ)) (y : V) :
    ‖g y‖ ≤ ∫ x, ‖𝓕 g x‖ := by
  calc
    _ = ‖𝓕⁻ (𝓕 g) y‖ := by rw [fourierInv_fourier_eq]
    _ ≤ _ := by
      rw [fourierInv_coe, Real.fourierInv_eq']
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      simp only [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma plancherel_bound (g : 𝓢(V, ℂ)) (M : ℝ) (hm : ∀ x, ‖𝓕 g x‖ ≤ M) :
    (∫ y, ‖g y‖ ^ 2) ≤ M * ∫ x, ‖𝓕 g x‖ := by
  rw [← integral_norm_sq_fourier, ← integral_const_mul]
  apply integral_mono (sq_int (𝓕 g)) ((𝓕 g).integrable.norm.const_mul M)
  intro x
  simp only [sq]
  exact mul_le_mul_of_nonneg_right (hm x) (norm_nonneg _)

private lemma convert_osc {n : ℕ} {φ : Space n → ℝ} {f : Space n → ℂ}
    (hφ : ContDiff ℝ ∞ (fun y => (φ y : ℂ) * Complex.I))
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (l : ℝ) :
    osc f φ l = fun x => 𝓕 (wave hφ hf hc l) ((-2 * π : ℝ)⁻¹ • x) := by
  funext x
  rw [osc, fourier_coe, Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with y
  rw [wave_apply, smul_eq_mul, ← mul_assoc, ← Complex.exp_add, real_inner_smul_right,
    ← mul_assoc (-2 * π), mul_inv_cancel₀ (by exact mul_ne_zero (by norm_num) pi_ne_zero), one_mul]
  push_cast
  ring_nf

end OscEstimate

open OscEstimate

theorem OMA.solution : type_of% @OMA.S_mo_334521_c2.main := by
  intro n f φ hf hc hφ
  let p := fun y => (φ y : ℂ) * Complex.I
  have hp : ContDiff ℝ ∞ p := (Complex.ofRealCLM.contDiff.comp hφ).mul contDiff_const
  have hu (l : ℝ) (y : Space n) : ‖Complex.exp (l * p y)‖ = 1 := by
    unfold p
    rw [← mul_assoc, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  let g := wave hp hf hc
  have hnorm (l : ℝ) (y : Space n) : ‖g l y‖ = ‖f y‖ := by
    rw [show g = wave hp hf hc from rfl, wave_apply, norm_mul, hu, one_mul]
  obtain ⟨C, hC, hbound⟩ := l1_estimate g (fun k => moment hp hu k hf hc)
  have hdim : Module.finrank ℝ (Space n) = n := finrank_euclideanSpace_fin
  rw [hdim] at hbound
  have hne : (-2 * π : ℝ) ≠ 0 := mul_ne_zero (by norm_num) pi_ne_zero
  have hpos : 0 < (2 * π) ^ n := by positivity
  refine ⟨(2 * π) ^ n * C, mul_pos hpos hC, fun l => ?_⟩
  have he : osc f φ l = fun x => 𝓕 (g l) ((-2 * π : ℝ)⁻¹ • x) :=
    convert_osc (φ := φ) hp hf hc l
  have hL : (∫ x, ‖osc f φ l x‖) = (2 * π) ^ n * ∫ x, ‖𝓕 (g l) x‖ := by
    rw [he, Measure.integral_comp_inv_smul volume (fun x => ‖𝓕 (g l) x‖),
      hdim, smul_eq_mul, abs_pow, abs_mul, abs_neg, abs_of_pos pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [hL]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [he]
    exact (𝓕 (g l)).integrable.comp_smul (inv_ne_zero hne)
  · intro y
    rw [← hnorm l y]
    exact mul_le_mul_of_nonneg_left (inversion_bound (g l) y) hpos.le
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbound l) hpos.le
  · intro M hM
    have hM' (x : Space n) : ‖𝓕 (g l) x‖ ≤ M := by
      have hh := hM ((-2 * π : ℝ) • x)
      simp only [he, inv_smul_smul₀ hne] at hh
      exact hh
    have he' := plancherel_bound (g l) M hM'
    simp only [hnorm] at he'
    rw [mul_left_comm M]
    exact mul_le_mul_of_nonneg_left he' hpos.le

end
