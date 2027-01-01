import OMAStatements.S_mo_436342_c2

/-!
在 α = 1 时，不存在可行的 β。先用 Fourier 反演找到在原点附近为零、
半阶导数在原点非零的光滑紧支撑函数 f。取 f(s²x)/s 的 n 个副本，
逐次选取足够小的正数 s，使支撑两两不交。这样右端两项的平方和至多
线性增长，而每个副本的半阶导数在 [-1,1] 上都接近同一个非零值，
迫使左端的平方至少按 n² 增长。
-/

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal FourierTransform ContDiff RealInnerProductSpace

namespace OMA.S_mo_436342_c2

noncomputable section

private def symbol (f : ℝ → ℂ) (u : ℝ) : ℂ := (Real.sqrt |2 * Real.pi * u| : ℂ) * 𝓕 f u

variable {f g : ℝ → ℂ}

private lemma ft_diff (hc : Continuous f) (hk : HasCompactSupport f) :
    Differentiable ℝ (𝓕 f) :=
  Real.differentiable_fourier (hc.integrable_of_hasCompactSupport hk)
    ((continuous_norm.mul hc.norm).integrable_of_hasCompactSupport hk.norm.mul_left)

private lemma sym_cont (hc : Continuous f) (hk : HasCompactSupport f) :
    Continuous (symbol f) :=
  (Complex.continuous_ofReal.comp
    (show Continuous (fun x : ℝ => Real.sqrt |2 * Real.pi * x|) by fun_prop)).mul
      (ft_diff hc hk).continuous

private lemma sym_int (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) :
    Integrable (symbol f) := by
  let F := 𝓕 (hk.toSchwartzMap hf)
  have h₁ : Integrable (fun x : ℝ => ‖x‖ * ‖𝓕 f x‖) := by
    have hi := F.integrable_pow_mul volume 1
    simp only [pow_one] at hi
    exact hi
  have h₀ : Integrable (𝓕 f) := F.integrable
  apply ((h₀.norm.add h₁).const_mul (Real.sqrt |2 * Real.pi|)).mono'
    (sym_cont hf.continuous hk).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  simp only [symbol, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Pi.add_apply, ← one_add_mul]
  rw [abs_mul, Real.sqrt_mul (abs_nonneg _), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  nlinarith [Real.sq_sqrt (abs_nonneg x), sq_nonneg (Real.sqrt |x| - 1)]

private lemma ft_cont (h : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ h

private lemma hd_cont (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) :
    Continuous (halfDerivative f) := by
  change Continuous (𝓕⁻ (symbol f))
  simp_rw [show 𝓕⁻ (symbol f) = (𝓕 (symbol f)) ∘ Neg.neg from
    funext (Real.fourierInv_eq_fourier_neg _)]
  exact (ft_cont (sym_int hf hk)).comp continuous_neg

private lemma ft_add (h : Integrable f) (k : Integrable g) :
    𝓕 (f + g) = 𝓕 f + 𝓕 g :=
  VectorFourier.fourierIntegral_add Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ h k

private lemma hd_add (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hl : HasCompactSupport g) (x : ℝ) :
    halfDerivative (f + g) x = halfDerivative f x + halfDerivative g x := by
  have eq : symbol (f + g) = symbol f + symbol g := by
    funext u
    simp only [symbol, ft_add (hf.continuous.integrable_of_hasCompactSupport hk)
      (hg.continuous.integrable_of_hasCompactSupport hl), Pi.add_apply, mul_add]
  change 𝓕⁻ (symbol (f + g)) x = 𝓕⁻ (symbol f) x + 𝓕⁻ (symbol g) x
  simp only [eq, Real.fourierInv_eq_fourier_neg, ft_add (sym_int hf hk) (sym_int hg hl),
    Pi.add_apply]

/- A test function of nonzero integral cannot have compactly supported
half derivative. Otherwise the square of the real part of the quotient
of their transforms would make the absolute value differentiable at 0. -/
private lemma nonlocal_hd (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (hn : 𝓕 f 0 ≠ 0) : ¬ HasCompactSupport (halfDerivative f) := by
  intro h
  have hi : Integrable (𝓕 (symbol f)) := by
    have hc : HasCompactSupport (fun x => halfDerivative f (-x)) :=
      h.comp_homeomorph (Homeomorph.neg ℝ)
    have he : (fun x => halfDerivative f (-x)) = 𝓕 (symbol f) := by
      funext x
      change 𝓕⁻ (symbol f) (-x) = _
      rw [Real.fourierInv_eq_fourier_neg, neg_neg]
    rw [he] at hc
    exact (ft_cont (sym_int hf hk)).integrable_of_hasCompactSupport hc
  have he : 𝓕 (halfDerivative f) = symbol f :=
    (sym_cont hf.continuous hk).fourier_fourierInv_eq (sym_int hf hk) hi
  have hd := ft_diff (hd_cont hf hk) h
  rw [he] at hd
  have df := ft_diff hf.continuous hk
  have hq := (hd 0).div (df 0) hn
  have hr := (Complex.reCLM.differentiableAt.comp (0 : ℝ) hq).pow 2
  apply not_differentiableAt_abs_zero
  apply (hr.div_const (2 * Real.pi)).congr_of_eventuallyEq
  filter_upwards [df.continuous.continuousAt.eventually_ne hn] with x hx
  change |x| = (symbol f x / 𝓕 f x).re ^ 2 / (2 * Real.pi)
  rw [symbol, mul_div_cancel_right₀ _ hx, Complex.ofReal_re, Real.sq_sqrt (abs_nonneg _)]
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), mul_div_cancel_left₀ _ (by positivity)]

private lemma shift (f : ℝ → ℂ) (c : ℝ) :
    halfDerivative (fun y => f (y + c)) 0 = halfDerivative f c := by
  have he : 𝓕 (fun y => f (y + c)) =
      fun w => 𝐞 (inner ℝ c w) • 𝓕 f w :=
    VectorFourier.fourierIntegral_comp_add_right _ _ (innerₗ ℝ) f c
  simp only [halfDerivative, Real.fourierInv_eq, he, inner_zero_right,
    AddChar.map_zero_eq_one, one_smul, real_inner_comm (x := c),
    Circle.smul_def, smul_eq_mul]
  apply integral_congr_ae
  filter_upwards with x
  ring

private lemma seed : ∃ f : ℝ → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    (∀ x : ℝ, |x| < 1 → f x = 0) ∧ halfDerivative f 0 ≠ 0 := by
  let B : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let g : ℝ → ℂ := fun x => B x
  have hg : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp B.contDiff
  have hk : HasCompactSupport g :=
    B.hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hn : 𝓕 g 0 ≠ 0 := by
    have hp : 0 < ∫ x, B x := B.integral_pos
    simpa [Real.fourier_real_eq, g, integral_complex_ofReal] using hp.ne'
  obtain ⟨c, hc, hd⟩ : ∃ c : ℝ, c ∉ Icc (-3 : ℝ) 3 ∧ halfDerivative g c ≠ 0 := by
    by_contra! h
    exact nonlocal_hd hg hk hn (HasCompactSupport.intro isCompact_Icc h)
  refine ⟨fun x => g (x + c), hg.comp (contDiff_id.add contDiff_const),
    hk.comp_homeomorph (Homeomorph.addRight c), ?_, (shift g c).symm ▸ hd⟩
  intro x hx
  have hdist : B.rOut ≤ dist (x + c) 0 := by
    rw [Real.dist_eq, sub_zero]
    change (2 : ℝ) ≤ _
    by_contra! he
    exact hc (by rw [abs_lt] at hx he; constructor <;> linarith)
  simp [g, B.zero_of_le_dist hdist]

/- Dilation by s² and multiplication by 1/s leave the amplitude of
the half derivative unchanged. -/
private def dil (s : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ := (s : ℂ)⁻¹ * f (s ^ 2 * x)

variable {s : ℝ}

private lemma dil_smooth (hf : ContDiff ℝ ∞ f) (s : ℝ) : ContDiff ℝ ∞ (dil s f) :=
  contDiff_const.mul (hf.comp (contDiff_const.mul contDiff_id))

private lemma dil_compact (hk : HasCompactSupport f) (hs : 0 < s) :
    HasCompactSupport (dil s f) :=
  (hk.comp_smul (show s ^ 2 ≠ 0 by positivity)).mul_left (f := fun _ => (s : ℂ)⁻¹)

private lemma ft_dil (hs : 0 < s) (f : ℝ → ℂ) (u : ℝ) :
    𝓕 (dil s f) (s ^ 2 * u) = ((s : ℂ) ^ 2)⁻¹ * ((s : ℂ)⁻¹ * 𝓕 f u) := by
  rw [Real.fourier_real_eq, Real.fourier_real_eq, ← integral_const_mul]
  have h := Measure.integral_comp_mul_left
    (fun v : ℝ => (s : ℂ)⁻¹ * (𝐞 (-(v * u)) • f v)) (s ^ 2)
  rw [abs_of_pos (by positivity : 0 < (s ^ 2)⁻¹), Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_pow] at h
  rw [← h]
  apply integral_congr_ae
  filter_upwards with x
  rw [show x * (s ^ 2 * u) = s ^ 2 * x * u by ring]
  simp only [dil, Circle.smul_def, smul_eq_mul]
  ring

private lemma hd_dil (hs : 0 < s) (f : ℝ → ℂ) (x : ℝ) :
    halfDerivative (dil s f) x = halfDerivative f (s ^ 2 * x) := by
  change 𝓕⁻ (symbol (dil s f)) x = 𝓕⁻ (symbol f) (s ^ 2 * x)
  rw [Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg,
    Real.fourier_real_eq, Real.fourier_real_eq]
  let G : ℝ → ℂ := fun v => 𝐞 (-(v * -x)) • symbol (dil s f) v
  have h := Measure.integral_comp_mul_left G (s ^ 2)
  rw [abs_of_pos (by positivity : 0 < (s ^ 2)⁻¹), Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_pow] at h
  apply mul_left_cancel₀ (show ((s : ℂ) ^ 2)⁻¹ ≠ 0 from
    inv_ne_zero (pow_ne_zero _ (by exact_mod_cast hs.ne')))
  rw [← h, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  dsimp only [G, symbol]
  rw [ft_dil hs, mul_left_comm (2 * Real.pi) (s ^ 2) u, abs_mul, abs_of_nonneg (sq_nonneg s), Real.sqrt_mul (sq_nonneg s),
    Real.sqrt_sq hs.le, Complex.ofReal_mul, show s ^ 2 * u * -x = u * -(s ^ 2 * x) by ring]
  simp only [Circle.smul_def, smul_eq_mul]
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  field_simp

private lemma deriv_dil (hs : 0 < s) (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    deriv (dil s f) x = (s : ℂ) * deriv f (s ^ 2 * x) := by
  have h := (((hf.differentiable (by simp) (s ^ 2 * x)).hasDerivAt).scomp x
    ((hasDerivAt_id' x).const_mul (s ^ 2))).const_mul (s : ℂ)⁻¹
  change deriv (fun y => (s : ℂ)⁻¹ * (f ∘ fun z => s ^ 2 * z) y) x = _
  rw [h.deriv, mul_one, Complex.real_smul, Complex.ofReal_pow]
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  field_simp

private def energy (f : ℝ → ℂ) (x : ℝ) :=
  ‖deriv f x‖ ^ 2 + ‖f x‖ ^ 2 / (1 + x ^ 2)

private def cost (f : ℝ → ℂ) (x : ℝ) := ‖deriv f x‖ ^ 2 + ‖f x‖ ^ 2

private lemma energy_int (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) :
    Integrable (energy f) := by
  have hc : Continuous (energy f) := by
    unfold energy
    exact ((hf.continuous_deriv (by simp)).norm.pow 2).add
      ((hf.continuous.norm.pow 2).div (by fun_prop) (by intro x; positivity))
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro hk.isCompact
  intro x hx
  simp [energy, deriv_of_notMem_tsupport hx, image_eq_zero_of_notMem_tsupport hx]

private lemma scaled_cost_int (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (hs : 0 < s) : Integrable (fun x => s ^ 2 * cost f (s ^ 2 * x)) := by
  have hc : Continuous (cost f) :=
    ((hf.continuous_deriv (by simp)).norm.pow 2).add (hf.continuous.norm.pow 2)
  have hm : HasCompactSupport (cost f) := by
    apply HasCompactSupport.intro hk.isCompact
    intro x hx
    simp [cost, deriv_of_notMem_tsupport hx, image_eq_zero_of_notMem_tsupport hx]
  have hi : Integrable (cost f) := hc.integrable_of_hasCompactSupport hm
  exact (hi.comp_mul_left' (show s ^ 2 ≠ 0 by positivity)).const_mul (s ^ 2)

private lemma energy_dil (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (hz : ∀ x : ℝ, |x| < 1 → f x = 0) (hs : 0 < s) :
    (∫ x, energy (dil s f) x) ≤ ∫ x, cost f x := by
  calc
    _ ≤ ∫ x, s ^ 2 * cost f (s ^ 2 * x) := by
      apply integral_mono (energy_int (dil_smooth hf s) (dil_compact hk hs))
        (scaled_cost_int hf hk hs)
      intro x
      simp only [energy, deriv_dil hs hf, cost, dil, norm_mul, norm_inv,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, mul_pow, mul_add]
      apply add_le_add le_rfl
      by_cases hx : |s ^ 2 * x| < 1
      · simp [hz _ hx]
      have h : 1 ≤ (s ^ 2 * x) ^ 2 := by
        simpa only [sq_abs, one_pow] using pow_le_pow_left₀
          (by norm_num : (0 : ℝ) ≤ 1) (le_of_not_gt hx) 2
      rw [div_le_iff₀ (by positivity), inv_pow, inv_mul_le_iff₀ (by positivity)]
      calc
        _ = 1 * ‖f (s ^ 2 * x)‖ ^ 2 := (one_mul _).symm
        _ ≤ ((s ^ 2 * x) ^ 2 + (s ^ 2) ^ 2) * ‖f (s ^ 2 * x)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (h.trans (le_add_of_nonneg_right (sq_nonneg _))) (sq_nonneg _)
        _ = _ := by ring
    _ = _ := by
      rw [integral_const_mul, Measure.integral_comp_mul_left (cost f),
        abs_of_pos (by positivity : 0 < (s ^ 2)⁻¹), smul_eq_mul, mul_inv_cancel_left₀ (by positivity)]

private lemma energy_add (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hl : HasCompactSupport g)
    (hd : ∀ x ∈ tsupport f, x ∉ tsupport g) :
    (∫ x, energy (f + g) x) = (∫ x, energy f x) + ∫ x, energy g x := by
  rw [← integral_add (energy_int hf hk) (energy_int hg hl)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [energy, Pi.add_apply,
    deriv_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  by_cases hx : x ∈ tsupport f
  · simp [deriv_of_notMem_tsupport (hd x hx), image_eq_zero_of_notMem_tsupport (hd x hx)]
  · simp [deriv_of_notMem_tsupport hx, image_eq_zero_of_notMem_tsupport hx]

/- Choose a new copy outside any given compact support. On [-1,1]
its half derivative stays uniformly close to the same nonzero value. -/
private lemma new_copy (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (hz : ∀ x : ℝ, |x| < 1 → f x = 0) (hn : halfDerivative f 0 ≠ 0)
    (hl : HasCompactSupport g) :
    ∃ s : ℝ, 0 < s ∧ (∀ x ∈ tsupport g, x ∉ tsupport (dil s f)) ∧
      ∀ x ∈ Icc (-1 : ℝ) 1, ‖halfDerivative (dil s f) x - halfDerivative f 0‖ ≤
        ‖halfDerivative f 0‖ / 2 := by
  obtain ⟨R, hR, hsub⟩ := hl.isCompact.isBounded.subset_closedBall_lt 1 0
  have hR' : 0 < R := by linarith
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp
    ((hd_cont hf hk).continuousAt (x := 0)) (‖halfDerivative f 0‖ / 2)
      (half_pos (norm_pos_iff.mpr hn))
  obtain ⟨r, hr, hr'⟩ := exists_between (show 0 < min δ (1 / R) by positivity)
  let s := Real.sqrt r
  have hs : 0 < s := Real.sqrt_pos.mpr hr
  have hsq : s ^ 2 = r := Real.sq_sqrt hr.le
  have hsmall : s ^ 2 * R < 1 := by
    rw [hsq]
    exact (lt_div_iff₀ hR').mp (lt_min_iff.mp hr').2
  refine ⟨s, hs, ?_, ?_⟩
  · have ht : tsupport (dil s f) ⊆ {x : ℝ | 1 ≤ |s ^ 2 * x|} := by
      apply closure_minimal _ (isClosed_le continuous_const (by fun_prop))
      intro x hx
      change 1 ≤ |s ^ 2 * x|
      by_contra! h
      exact hx (by simp [dil, hz _ h])
    intro x hx hmem
    have hbound : |x| ≤ R := by
      simpa [Metric.mem_closedBall, Real.dist_eq] using hsub hx
    have hu : 1 ≤ |s ^ 2 * x| := ht hmem
    rw [abs_mul, abs_of_nonneg (sq_nonneg s)] at hu
    exact hsmall.not_ge (hu.trans (mul_le_mul_of_nonneg_left hbound (sq_nonneg _)))
  · intro x hx
    rw [hd_dil hs, ← dist_eq_norm]
    apply le_of_lt
    apply hnear
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (sq_nonneg s), hsq]
    exact (mul_le_of_le_one_right hr.le (abs_le.mpr hx)).trans_lt (lt_min_iff.mp hr').1

private lemma many_copies (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (hz : ∀ x : ℝ, |x| < 1 → f x = 0) (hn : halfDerivative f 0 ≠ 0) (n : ℕ) :
    ∃ g : ℝ → ℂ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (∫ x, energy g x) ≤ n * ∫ x, cost f x ∧
      ∀ x ∈ Icc (-1 : ℝ) 1,
        ‖halfDerivative g x - (n : ℂ) * halfDerivative f 0‖ ≤ n * (‖halfDerivative f 0‖ / 2) := by
  induction n with
  | zero =>
    refine ⟨0, contDiff_const, HasCompactSupport.zero, ?_, ?_⟩
    · simp [energy]
    · intro x _
      simp [halfDerivative, Real.fourierInv_eq, Real.fourier_eq]
  | succ n ih =>
    obtain ⟨g, hg, hl, he, hclose⟩ := ih
    obtain ⟨s, hs, hdis, hnear⟩ := new_copy hf hk hz hn hl
    have hd := dil_smooth hf s
    have hc := dil_compact hk hs
    refine ⟨g + dil s f, hg.add hd, hl.add hc, ?_, ?_⟩
    · rw [energy_add hg hl hd hc hdis, Nat.cast_succ, add_mul, one_mul]
      exact add_le_add he (energy_dil hf hk hz hs)
    · intro x hx
      rw [hd_add hg hl hd hc, Nat.cast_succ, Nat.cast_succ, add_mul, one_mul,
        add_mul, one_mul, add_sub_add_comm]
      exact (norm_add_le _ _).trans (add_le_add (hclose x hx) (hnear x hx))

private lemma lower_bound {b D : ℝ} (hb : 0 ≤ b) (hD : 0 ≤ D)
    (hg : ContDiff ℝ ∞ g) (hl : HasCompactSupport g)
    (h : ∀ x ∈ Icc (-1 : ℝ) 1, D ≤ ‖halfDerivative g x‖) :
    2 * (D ^ 2 / (2 : ℝ) ^ b) ≤
      ∫ x in Icc (-1 : ℝ) 1, ‖halfDerivative g x‖ ^ 2 / (1 + x ^ 2) ^ b := by
  have hc : Continuous (fun x : ℝ => ‖halfDerivative g x‖ ^ 2 / (1 + x ^ 2) ^ b) :=
    ((hd_cont hg hl).norm.pow 2).div
      ((Real.continuous_rpow_const hb).comp (by fun_prop)) (by intro x; positivity)
  calc
    _ = ∫ _x in Icc (-1 : ℝ) 1, D ^ 2 / (2 : ℝ) ^ b := by
      rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num),
        smul_eq_mul]
      norm_num
    _ ≤ _ := by
      apply setIntegral_mono_on (integrableOn_const (by simp)) (hc.integrableOn_Icc)
        measurableSet_Icc
      intro x hx
      have hsq : x ^ 2 ≤ 1 := by
        nlinarith [hx.1, hx.2]
      exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ hD (h x hx) 2) (by positivity)
        (Real.rpow_le_rpow (by positivity) (by linarith) hb)

private lemma weight_cont (a : ℝ) : Continuous (weight a) := by
  unfold weight
  exact (continuous_const.add (continuous_id'.pow 2)).rpow_const (by
    intro x
    left
    dsimp
    positivity)

private lemma weight_sq (a x : ℝ) (z : ℂ) :
    ‖(weight a x : ℂ) * z‖ ^ 2 = ‖z‖ ^ 2 / (1 + x ^ 2) ^ a := by
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, weight,
    ← Real.rpow_mul_natCast (by positivity), show -a / 2 * ((2 : ℕ) : ℝ) = -a by norm_num,
    Real.rpow_neg (by positivity), div_eq_mul_inv, mul_comm]

private lemma l2_sq {μ : Measure ℝ} (hf : Continuous f) :
    (eLpNorm f 2 μ).toReal ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [toReal_eLpNorm hf.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))

private lemma energy_eq (hg : ContDiff ℝ ∞ g) (hl : HasCompactSupport g) :
    (∫ x, energy g x) = (l2Norm (deriv g)).toReal ^ 2 +
      (l2Norm (fun x => (weight 1 x : ℂ) * g x)).toReal ^ 2 := by
  have hd := hg.continuous_deriv (by simp)
  have hw : Continuous (fun x => (weight 1 x : ℂ) * g x) :=
    (Complex.continuous_ofReal.comp (weight_cont 1)).mul hg.continuous
  unfold l2Norm
  rw [l2_sq hd, l2_sq hw]
  simp only [weight_sq, Real.rpow_one]
  have hi : Integrable (fun x => ‖deriv g x‖ ^ 2) := by
    have hcont : Continuous (fun x => ‖deriv g x‖ ^ 2) := hd.norm.pow 2
    apply hcont.integrable_of_hasCompactSupport
    apply HasCompactSupport.intro hl.isCompact
    intro x hx
    simp [deriv_of_notMem_tsupport hx]
  have hj : Integrable (fun x => ‖g x‖ ^ 2 / (1 + x ^ 2)) := by
    apply ((hg.continuous.norm.pow 2).div (by fun_prop) (by intro x; positivity)
      : Continuous (fun x => ‖g x‖ ^ 2 / (1 + x ^ 2))).integrable_of_hasCompactSupport
    apply HasCompactSupport.intro hl.isCompact
    intro x hx
    simp [image_eq_zero_of_notMem_tsupport hx]
  exact integral_add hi hj

private lemma squared_bound {b : ℝ} (h : b ∈ Admissible 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : ℝ → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g →
      (∫ x in Icc (-1 : ℝ) 1, ‖halfDerivative g x‖ ^ 2 / (1 + x ^ 2) ^ b) ≤
        C * ∫ x, energy g x := by
  obtain ⟨_, c, hc, H⟩ := h
  refine ⟨(c : ℝ) ^ 2 * 2, by positivity, ?_⟩
  intro g hg hl
  let u := fun x => (weight b x : ℂ) * halfDerivative g x
  let v := fun x => (weight 1 x : ℂ) * g x
  have hu : Continuous u :=
    (Complex.continuous_ofReal.comp (weight_cont b)).mul (hd_cont hg hl)
  have hv : Continuous v :=
    (Complex.continuous_ofReal.comp (weight_cont 1)).mul hg.continuous
  have hkv : HasCompactSupport v := hl.mul_left (f := fun x => (weight 1 x : ℂ))
  have h₁ : l2Norm (deriv g) ≠ ⊤ :=
    ((hg.continuous_deriv (by simp)).memLp_of_hasCompactSupport hl.deriv).eLpNorm_ne_top
  have h₂ : l2Norm v ≠ ⊤ := (hv.memLp_of_hasCompactSupport hkv).eLpNorm_ne_top
  have hle : eLpNorm u 2 (volume.restrict (Icc (-1 : ℝ) 1)) ≤
      (c : ℝ≥0∞) * (l2Norm (deriv g) + l2Norm v) :=
    (eLpNorm_mono_measure u Measure.restrict_le_self).trans (H g hg hl)
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.add_ne_top.mpr ⟨h₁, h₂⟩)) hle
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_add h₁ h₂] at hr
  have hs := pow_le_pow_left₀ ENNReal.toReal_nonneg hr 2
  rw [l2_sq hu, mul_pow] at hs
  simp only [u, weight_sq] at hs
  rw [energy_eq hg hl, mul_assoc]
  apply hs.trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  change ((l2Norm (deriv g)).toReal + (l2Norm v).toReal) ^ 2 ≤
    2 * ((l2Norm (deriv g)).toReal ^ 2 + (l2Norm v).toReal ^ 2)
  nlinarith [sq_nonneg ((l2Norm (deriv g)).toReal - (l2Norm v).toReal)]

private lemma no_exponent : ¬ (Admissible 1).Nonempty := by
  rintro ⟨b, h⟩
  have hb := h.1
  obtain ⟨C, hC, H⟩ := squared_bound h
  obtain ⟨f, hf, hk, hz, hn⟩ := seed
  let d := ‖halfDerivative f 0‖ / 2
  have hd : 0 < d := half_pos (norm_pos_iff.mpr hn)
  let A := ∫ x, cost f x
  let K := 2 * (d ^ 2 / (2 : ℝ) ^ b)
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨n, hn'⟩ := exists_nat_gt (max 0 (C * A / K))
  obtain ⟨hn₀, hn₁⟩ := max_lt_iff.mp hn'
  obtain ⟨g, hg, hl, he, hclose⟩ := many_copies hf hk hz hn n
  have hlow : ∀ x ∈ Icc (-1 : ℝ) 1, n * d ≤ ‖halfDerivative g x‖ := by
    intro x hx
    have h := norm_sub_norm_le ((n : ℂ) * halfDerivative f 0) (halfDerivative g x)
    rw [norm_sub_rev, norm_mul, Complex.norm_natCast] at h
    unfold d
    linarith [hclose x hx]
  have hu := H g hg hl
  have hle : (n : ℝ) * (n * K) ≤ n * (C * A) := by
    calc
      _ = 2 * ((n * d) ^ 2 / (2 : ℝ) ^ b) := by unfold K; ring
      _ ≤ _ := lower_bound hb (by positivity) hg hl hlow
      _ ≤ C * (∫ x, energy g x) := hu
      _ ≤ C * (n * A) := mul_le_mul_of_nonneg_left he hC.le
      _ = _ := by ring
  exact (mul_lt_mul_of_pos_left ((div_lt_iff₀ hK).mp hn₁) hn₀).not_ge hle

end

end OMA.S_mo_436342_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_436342_c2.main) := by
  intro h
  exact OMA.S_mo_436342_c2.no_exponent (h 1 one_pos le_rfl).1
