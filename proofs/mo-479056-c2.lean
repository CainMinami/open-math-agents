import OMAStatements.S_mo_479056_c2

open Filter MeasureTheory Set FourierTransform
open scoped Topology ContDiff ComplexConjugate Real
open OMA.S_mo_479056_c2

noncomputable section
namespace FresnelGrid

variable {s : ℝ} {N : ℕ}

lemma phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  simp [phase, add_mul, Complex.exp_add]

lemma phase_sub (x y : ℝ) : phase (x - y) = conj (phase y) * phase x := by
  simp [phase, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  ring

lemma phase_pow (x : ℝ) (n : ℕ) : phase (n * x) = phase x ^ n := by
  simp [phase, mul_assoc, Complex.exp_nat_mul]

@[simp] lemma phase_norm (x : ℝ) : ‖phase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma roots (hN : 0 < N) (i j : Fin N) (hne : i ≠ j) :
    ∑ k : Fin N, phase (2 * π * (i.val - (j.val : ℝ)) / N) ^ k.val = 0 := by
  let t := 2 * π * (i.val - (j.val : ℝ)) / N
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hp : phase t ^ N = 1 := by
    rw [← phase_pow, show (N : ℝ) * t = ((i.val : ℤ) - j.val : ℤ) * (2 * π : ℝ) by
      dsimp [t]; push_cast; field_simp]
    change (↑(Circle.exp _) : ℂ) = 1
    rw [Circle.exp_int_mul_two_pi]; rfl
  have hne' : phase t ≠ 1 := by
    intro h
    have he : Circle.exp t = 1 := Subtype.ext h
    obtain ⟨z, hz⟩ := Circle.exp_eq_one.mp he
    have hz' : (i.val : ℝ) - j.val = z * (N : ℝ) := by
      apply mul_left_cancel₀ (show (2 : ℝ) * π ≠ 0 by positivity)
      dsimp [t] at hz
      rw [div_eq_iff hn.ne'] at hz
      rw [hz]; ring
    have hi : (i.val : ℤ) - j.val = z * (N : ℤ) := by exact_mod_cast hz'
    have : z = 0 := by
      have h1 := i.isLt
      have h2 := j.isLt
      by_contra hz0
      rcases lt_or_gt_of_ne hz0 with hneg | hpos
      · have := mul_le_mul_of_nonneg_right (show z ≤ -1 by omega) (Int.natCast_nonneg N)
        nlinarith [show (0 : ℤ) ≤ i.val by omega, show (j.val : ℤ) < N by omega]
      · have := mul_le_mul_of_nonneg_right (show 1 ≤ z by omega) (Int.natCast_nonneg N)
        nlinarith [show (0 : ℤ) ≤ j.val by omega, show (i.val : ℤ) < N by omega]
    subst z
    simp at hi
    exact hne (Fin.ext (by omega))
  rw [Fin.sum_univ_eq_sum_range (fun k => phase t ^ k), geom_sum_eq hne', hp]
  simp

lemma hpitch (hs : 0 < s) (hN : 0 < N) : 0 < pitch s N := by unfold pitch; positivity

lemma pitch_sq (hs : 0 < s) (N : ℕ) : pitch s N ^ 2 = s / N := by
  simp [pitch, div_pow, Real.sq_sqrt hs.le]

/- 两列相乘时输出相位抵消。剩余相位沿网格等差变化，
   相邻项的比值只取决于列指标之差。 -/
lemma unitary_grid (far : Bool) (hs : 0 < s) (hN : 0 < N) :
    (propagator far s N).conjTranspose * propagator far s N = 1 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hc : ((pitch s N : ℂ) * (√s : ℂ)⁻¹) ^ 2 = (N : ℂ)⁻¹ := by
    rw [mul_pow, ← Complex.ofReal_pow, pitch_sq hs, inv_pow, ← Complex.ofReal_pow,
      Real.sq_sqrt hs.le, Complex.ofReal_div, Complex.ofReal_natCast]
    have : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    field_simp
  ext i j
  let d (x : ℝ) := angle far s x (point s N j) - angle far s x (point s N i)
  let b := d (-(N : ℝ) / 2 * pitch s N)
  let t := 2 * π * (i.val - (j.val : ℝ)) / N
  have hd (k : Fin N) : d (point s N k) = b + k.val * t := by
    have he : ((k.val : ℝ) * (2 * π * (i.val - (j.val : ℝ)) / N)) =
        k.val * (2 * π * (i.val - (j.val : ℝ))) * pitch s N ^ 2 / s := by
      rw [pitch_sq hs]; field_simp
    dsimp only [b, d, angle, point, t]
    rw [he]; ring
  rw [Matrix.mul_apply, Matrix.one_apply]
  calc
    _ = ∑ k : Fin N, (N : ℂ)⁻¹ * phase (d (point s N k)) := by
      apply Finset.sum_congr rfl
      intro k _
      simp only [Matrix.conjTranspose_apply, propagator, Matrix.of_apply, kernel,
        Complex.star_def, map_mul, map_inv₀, Complex.conj_ofReal, d, phase_sub, ← hc]
      ring
    _ = _ := by
      by_cases hij : i = j
      · subst j
        simp [d, phase, hN.ne']
      · simp only [hd, phase_add, phase_pow, ← Finset.mul_sum, if_neg hij]
        rw [roots hN i j hij, mul_zero, mul_zero]

lemma width_limit (s : ℝ) : Tendsto (pitch s) atTop (𝓝 0) :=
  (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop _

lemma extent (hs : 0 < s) : Tendsto (fun N : ℕ => N / 2 * pitch s N) atTop atTop := by
  have h := (Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).atTop_mul_const
      (show 0 < √s / 2 by positivity)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  change √(n : ℝ) * (√s / 2) = (n : ℝ) / 2 * (√s / √(n : ℝ))
  field_simp
  rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n)]

lemma cover (hs : 0 < s) {x : ℝ} {z : ℕ → ℝ} (hz : Tendsto z atTop (𝓝 x)) :
    ∀ᶠ n in atTop, ∃ i : Fin n, z n ∈ cell s n i := by
  filter_upwards [eventually_gt_atTop 0, hz.eventually (gt_mem_nhds (show x < x + 1 by linarith)),
    hz.eventually (lt_mem_nhds (show x - 1 < x by linarith)),
    (extent hs).eventually (eventually_gt_atTop (x + 1)),
    (extent hs).eventually (eventually_gt_atTop (1 - x))] with n hn hu hl hb ha
  have hp := hpitch hs hn
  let w := z n / pitch s n + n / 2
  have hw : 0 ≤ w := by
    dsimp [w]
    rw [← neg_le_iff_add_nonneg, le_div_iff₀ hp]
    linarith
  have hw' : w < n := by
    dsimp [w]
    rw [← lt_sub_iff_add_lt, div_lt_iff₀ hp]
    linarith
  refine ⟨⟨⌊w⌋₊, (Nat.floor_lt hw).mpr hw'⟩, ?_⟩
  simp only [cell, mem_Ico, point]
  constructor
  · rw [← le_div_iff₀ hp]
    linarith [show (⌊w⌋₊ : ℝ) ≤ z n / pitch s n + n / 2 from Nat.floor_le hw]
  · have h : z n / pitch s n < (⌊w⌋₊ : ℝ) + 1 - n / 2 := by
      rw [lt_sub_iff_add_lt]; exact Nat.lt_floor_add_one w
    linarith [(div_lt_iff₀ hp).mp h]

def snap (s : ℝ) (n : ℕ) (x : ℝ) : ℝ := by
  classical
  exact if h : ∃ i : Fin n, x ∈ cell s n i then point s n h.choose else 0

lemma snapped (hs : 0 < s) {x : ℝ} {z : ℕ → ℝ} (hz : Tendsto z atTop (𝓝 x)) :
    Tendsto (fun n => snap s n (z n)) atTop (𝓝 x) := by
  have h := hz.sub (width_limit s)
  rw [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h hz ?_ ?_
  · filter_upwards [cover hs hz] with n hn
    rw [snap, dif_pos hn]
    linarith [hn.choose_spec.2]
  · filter_upwards [cover hs hz] with n hn
    rw [snap, dif_pos hn]
    exact hn.choose_spec.1

section Steps
variable {E : Type} [NormedAddCommGroup E]

def stepFn (s : ℝ) (v : Fin N → E) (x : ℝ) :=
  ∑ i, (cell s N i).indicator (fun _ => v i) x

lemma step_out {x : ℝ} (v : Fin N → E) (hx : ¬ ∃ i : Fin N, x ∈ cell s N i) :
    stepFn s v x = 0 := by
  exact Finset.sum_eq_zero fun i _ => indicator_of_notMem (fun h => hx ⟨i, h⟩) _

lemma step_in (hs : 0 < s) {x : ℝ} (v : Fin N → E) (i : Fin N) (hi : x ∈ cell s N i) :
    stepFn s v x = v i := by
  have hp := hpitch hs (Nat.zero_lt_of_lt i.isLt)
  have aux (j k : Fin N) (h : j < k) : point s N j + pitch s N ≤ point s N k := by
    have hh : (j.val : ℝ) + 1 ≤ k.val := by exact_mod_cast (show j.val + 1 ≤ k.val from h)
    unfold point
    nlinarith
  unfold stepFn
  rw [Finset.sum_eq_single i, indicator_of_mem hi]
  · intro j _ hji
    apply indicator_of_notMem
    intro hj
    rcases lt_or_gt_of_ne hji with h | h
    · exact (not_lt_of_ge ((aux j i h).trans hi.1)) hj.2
    · exact (not_lt_of_ge ((aux i j h).trans hj.1)) hi.2
  · simp

lemma cell_int (s : ℝ) (i : Fin N) (c : E) :
    Integrable ((cell s N i).indicator fun _ => c) volume := by
  unfold cell
  rw [integrable_indicator_iff measurableSet_Ico]
  exact integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)

lemma step_int (s : ℝ) (v : Fin N → E) : Integrable (stepFn s v) volume :=
  integrable_finsetSum _ fun i _ => cell_int s i (v i)

variable [NormedSpace ℝ E] [CompleteSpace E]

lemma step_eq (s : ℝ) (v : Fin N → E) :
    (∫ x, stepFn s v x) = ∑ i, pitch s N • v i := by
  unfold stepFn
  rw [integral_finsetSum _ (fun i _ => cell_int s i (v i))]
  apply Finset.sum_congr rfl
  intro i _
  unfold cell
  rw [integral_indicator measurableSet_Ico, setIntegral_const, Real.volume_real_Ico,
    add_sub_cancel_left, max_eq_left (show 0 ≤ pitch s N by unfold pitch; positivity)]

/- 允许被积函数随 N 变化，以便同时处理跟随网格移动的观测位置。
   在每个单元上延拓左端点值，再应用支配收敛定理。 -/
lemma quadrature (hs : 0 < s) (g : ℕ → ℝ → E) (f : ℝ → E)
    (b : ℝ → ℝ) (hb : Continuous b) (hc : HasCompactSupport b)
    (hbound : ∀ n y, ‖g n y‖ ≤ b y)
    (hlim : ∀ y (z : ℕ → ℝ), Tendsto z atTop (𝓝 y) →
      Tendsto (fun n => g n (z n)) atTop (𝓝 (f y))) :
    Tendsto (fun n => ∑ i : Fin n, pitch s n • g n (point s n i)) atTop
      (𝓝 (∫ y : ℝ, f y)) := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hb
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hc.isCompact.isBounded
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  let A := Metric.closedBall (0 : ℝ) (R + 1)
  let F := fun n : ℕ => stepFn s (fun i : Fin n => g n (point s n i))
  have eqn (n : ℕ) : ∑ i : Fin n, pitch s n • g n (point s n i) = ∫ y, F n y :=
    (step_eq s _).symm
  simp_rw [eqn]
  apply tendsto_integral_filter_of_dominated_convergence (F := F) (A.indicator fun _ => C)
  · exact Eventually.of_forall fun n => (step_int s _).aestronglyMeasurable
  · filter_upwards [(width_limit s).eventually (gt_mem_nhds zero_lt_one)] with n hn
    refine ae_of_all _ fun y => ?_
    have h0 : 0 ≤ A.indicator (fun _ => C) y := indicator_nonneg (fun _ _ => hC0) _
    by_cases h : ∃ i : Fin n, y ∈ cell s n i
    · obtain ⟨i, hi⟩ := h
      unfold F
      rw [step_in hs _ i hi]
      refine (hbound n _).trans ?_
      by_cases he : b (point s n i) = 0
      · exact he.le.trans h0
      have hr := Metric.mem_closedBall.mp (hR (subset_tsupport b he))
      have hy : y ∈ A := by
        apply Metric.mem_closedBall.mpr
        apply (dist_triangle y (point s n i) 0).trans
        rw [add_comm R]; exact add_le_add (by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hi.1)]
          linarith [hi.2]) hr
      rw [indicator_of_mem hy]
      exact (le_abs_self _).trans (hC _)
    · unfold F
      rw [step_out _ h, norm_zero]
      exact h0
  · exact (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
  · refine ae_of_all _ fun y => ?_
    have hy : Tendsto (fun _ : ℕ => y) atTop (𝓝 y) := tendsto_const_nhds
    refine (hlim y _ (snapped hs hy)).congr' ?_
    filter_upwards [cover hs hy] with n hn
    unfold F
    rw [snap, dif_pos hn, step_in hs _ _ hn.choose_spec]

end Steps

lemma plain_sum (hs : 0 < s) (f : ℝ → ℝ) (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (fun n => ∑ i : Fin n, pitch s n * f (point s n i)) atTop (𝓝 (∫ y, f y)) :=
  quadrature hs (fun _ => f) f (fun y => ‖f y‖) hf.norm hc.norm (fun _ _ => le_rfl)
    (fun y _ hz => (hf.tendsto y).comp hz)

@[simp] lemma kernel_norm (far : Bool) (s x y : ℝ) : ‖kernel far s x y‖ = (√s)⁻¹ := by
  simp [kernel, Real.sqrt_nonneg]

set_option maxHeartbeats 600000 in
lemma local_limit (far : Bool) (hs : 0 < s) (f : ℝ → ℂ) (hf : Continuous f)
    (hc : HasCompactSupport f) (x : ℝ) (z : ℕ → ℝ) (hz : Tendsto z atTop (𝓝 x)) :
    Tendsto (fun n => field far s f n (z n)) atTop (𝓝 (propagated far s f x)) := by
  let g := fun n y => kernel far s (snap s n (z n)) y * f y
  have hk : Continuous (fun p : ℝ × ℝ => kernel far s p.1 p.2 * f p.2) := by
    unfold kernel phase angle
    split <;> fun_prop
  have h := quadrature hs g (fun y => kernel far s x y * f y)
    (fun y => (√s)⁻¹ * ‖f y‖) (by fun_prop) (hc.norm.mul_left (f := fun _ => (√s)⁻¹))
    (by intro n y; simp [g])
    (by intro y w hy; simpa only [Function.comp_def, g] using
          (hk.tendsto (x,y)).comp ((snapped hs hz).prodMk_nhds hy))
  refine h.congr' ?_
  filter_upwards [cover hs hz] with n hn
  change _ = stepFn s ((propagator far s n).mulVec (fun j => f (point s n j))) (z n)
  rw [step_in hs _ _ hn.choose_spec]
  simp only [Matrix.mulVec, dotProduct, propagator, Matrix.of_apply, g, snap, dif_pos hn,
    Complex.real_smul, mul_assoc]

lemma finite_power (U : Matrix (Fin N) (Fin N) ℂ) (hu : U.conjTranspose * U = 1)
    (v : Fin N → ℂ) : ∑ i, ‖U.mulVec v i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  have aux (w : Fin N → ℂ) : (↑(∑ i, ‖w i‖ ^ 2) : ℂ) = star w ⬝ᵥ w := by
    simp [dotProduct, Complex.conj_mul']
  apply Complex.ofReal_injective
  rw [aux, aux, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    hu, Matrix.vecMul_one]

lemma step_power (hs : 0 < s) (v : Fin N → ℂ) :
    (fun x => ‖stepFn s v x‖ ^ 2) = stepFn s (fun i => ‖v i‖ ^ 2) := by
  funext x
  by_cases h : ∃ i : Fin N, x ∈ cell s N i
  · obtain ⟨i, hi⟩ := h
    rw [step_in hs _ i hi, step_in hs _ i hi]
  · rw [step_out _ h, step_out _ h]; simp

lemma power_limit (far : Bool) (hs : 0 < s) (f : ℝ → ℂ) (hf : Continuous f)
    (hc : HasCompactSupport f) :
    Tendsto (fun n => ∫ x, ‖field far s f n x‖ ^ 2) atTop (𝓝 (∫ y, ‖f y‖ ^ 2)) := by
  have hc' : HasCompactSupport fun y => ‖f y‖ ^ 2 := by
    simp only [sq]
    exact hc.norm.mul_left (f := fun y => ‖f y‖)
  refine (plain_sum hs _ (hf.norm.pow 2) hc').congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  change _ = ∫ x, ‖stepFn s ((propagator far s n).mulVec (fun i => f (point s n i))) x‖ ^ 2
  rw [step_power hs, step_eq]
  simp only [Pi.pow_apply, smul_eq_mul, ← Finset.mul_sum, finite_power _ (unitary_grid far hs hn)]

lemma field_bound (far : Bool) (hs : 0 < s) (f : ℝ → ℂ) (hf : Continuous f)
    (hc : HasCompactSupport f) :
    ∃ M : ℝ, ∀ n x, ‖field far s f n x‖ ≤ M := by
  obtain ⟨C, hC⟩ := (plain_sum hs _ hf.norm hc.norm).bddAbove_range
  refine ⟨max 0 ((√s)⁻¹ * C), fun n x => ?_⟩
  let v := (propagator far s n).mulVec fun j => f (point s n j)
  change ‖stepFn s v x‖ ≤ _
  by_cases h : ∃ i : Fin n, x ∈ cell s n i
  · obtain ⟨i, hi⟩ := h
    rw [step_in hs v i hi]
    apply le_max_of_le_right
    have hp := hpitch hs (Nat.zero_lt_of_lt i.isLt)
    calc
      _ ≤ ∑ j, ‖propagator far s n i j * f (point s n j)‖ := norm_sum_le _ _
      _ = (√s)⁻¹ * ∑ j, pitch s n * ‖f (point s n j)‖ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        simp only [propagator, Matrix.of_apply, norm_mul, kernel_norm,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hC (mem_range_self n)) (by positivity)
  · rw [step_out _ h, norm_zero]
    exact le_max_left _ _

/- 先给输入乘上二次相位，再作 Fourier 变换和尺度变换。
   Schwartz 空间上的 Plancherel 定理给出连续场的总能量。 -/
lemma continuum (far : Bool) (hs : 0 < s) (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) :
    Continuous (propagated far s f) ∧ Integrable (fun x => ‖propagated far s f x‖) ∧
    Integrable (fun x => ‖propagated far s f x‖ ^ 2) ∧
    (∫ x, ‖propagated far s f x‖ ^ 2) = ∫ y, ‖f y‖ ^ 2 := by
  let q := fun y : ℝ => phase (π * y ^ 2 / s)
  let r := fun x : ℝ => (if far then 0 else π * x ^ 2 / s) - π / 4
  have hsmooth : ContDiff ℝ ∞ (q * f) := by
    apply ContDiff.mul _ hf
    have hcast : ContDiff ℝ ∞ (fun y : ℝ => ((π * y ^ 2 / s : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (show ContDiff ℝ ∞ (fun y : ℝ => π * y ^ 2 / s) by fun_prop)
    exact Complex.contDiff_exp.comp (hcast.mul contDiff_const)
  let g : SchwartzMap ℝ ℂ := (hc.mul_left (f := q)).toSchwartzMap hsmooth
  have hg (y : ℝ) : g y = q y * f y := rfl
  have he : propagated far s f = fun x =>
      (√s : ℂ)⁻¹ * phase (r x) * (𝓕 g) (x / s) := by
    funext x
    unfold propagated
    rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun y => ?_
    have ha : angle far s x y = r x + (-2 * π * y * (x / s)) + π * y ^ 2 / s := by
      unfold angle r; ring
    simp only [kernel, ha, phase_add, hg, smul_eq_mul]
    unfold q phase
    ring
  have hn (x : ℝ) : ‖propagated far s f x‖ = (√s)⁻¹ * ‖(𝓕 g) (x / s)‖ := by
    rw [he]
    simp [Real.sqrt_nonneg]
  have hn2 (x : ℝ) : ‖propagated far s f x‖ ^ 2 = s⁻¹ * ‖(𝓕 g) (x / s)‖ ^ 2 := by
    rw [hn, mul_pow, inv_pow, Real.sq_sqrt hs.le]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [he]
    have hr : Continuous r := by unfold r; split <;> fun_prop
    have hF := (𝓕 g).continuous
    unfold phase
    exact Continuous.mul (by fun_prop) (hF.comp (continuous_id.div_const s))
  · simp_rw [hn]
    exact (((𝓕 g).integrable).norm.comp_div hs.ne').const_mul _
  · simp_rw [hn2]
    have hF : Integrable (fun x => ‖(𝓕 g) x‖ ^ 2) :=
      (memLp_two_iff_integrable_sq_norm (𝓕 g).continuous.aestronglyMeasurable).mp
        ((𝓕 g).memLp 2)
    exact (hF.comp_div hs.ne').const_mul _
  · simp_rw [hn2]
    have hchange : (∫ x : ℝ, ‖(𝓕 g) (x / s)‖ ^ 2) = |s| • (∫ y : ℝ, ‖(𝓕 g) y‖ ^ 2) :=
      Measure.integral_comp_div (fun y : ℝ => ‖(𝓕 g) y‖ ^ 2) s
    rw [integral_const_mul, hchange,
      abs_of_pos hs, smul_eq_mul, inv_mul_cancel_left₀ hs.ne', g.integral_norm_sq_fourier]
    simp [hg, q]

/- 对交叉项用支配收敛，两个平方项则由能量收敛处理。 -/
lemma strong_limit (F : ℕ → ℝ → ℂ) (G : ℝ → ℂ)
    (hF : ∀ n, Integrable (F n)) (hF2 : ∀ n, Integrable (fun x => ‖F n x‖ ^ 2))
    (hG : Continuous G) (hG1 : Integrable (fun x => ‖G x‖))
    (hG2 : Integrable (fun x => ‖G x‖ ^ 2))
    (hb : ∃ M : ℝ, ∀ n x, ‖F n x‖ ≤ M)
    (hp : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (G x)))
    (he : Tendsto (fun n => ∫ x, ‖F n x‖ ^ 2) atTop (𝓝 (∫ x, ‖G x‖ ^ 2))) :
    (∀ n, Integrable (fun x => ‖F n x - G x‖ ^ 2)) ∧
    Tendsto (fun n => ∫ x, ‖F n x - G x‖ ^ 2) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := hb
  let B := fun x => M * ‖G x‖
  let H := fun n x => (F n x * conj (G x)).re
  have hm (n) : AEStronglyMeasurable (H n) volume :=
    Complex.continuous_re.comp_aestronglyMeasurable ((hF n).aestronglyMeasurable.mul
      (Complex.continuous_conj.comp hG).aestronglyMeasurable)
  have hbound (n) : ∀ᵐ x ∂volume, ‖H n x‖ ≤ B x := by
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_right (hM n x) (norm_nonneg _)
  have hi : Integrable B := hG1.const_mul M
  have ht : Tendsto (fun n => ∫ x, H n x) atTop (𝓝 (∫ x, ‖G x‖ ^ 2)) := by
    apply tendsto_integral_of_dominated_convergence B hm hi hbound
    refine ae_of_all _ fun x => ?_
    have h := Complex.continuous_re.continuousAt.tendsto.comp ((hp x).mul_const (conj (G x)))
    simpa only [Function.comp_def, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq] using h
  constructor
  · intro n
    have heq : (fun x => ‖F n x - G x‖ ^ 2) =
        fun x => ‖F n x‖ ^ 2 + ‖G x‖ ^ 2 - 2 * H n x := by
      funext x; simp only [H, Complex.sq_norm, Complex.normSq_sub]
    rw [heq]
    exact ((hF2 n).add hG2).sub ((hi.mono' (hm n) (hbound n)).const_mul 2)
  have h := (he.add (tendsto_const_nhds (x := ∫ x, ‖G x‖ ^ 2))).sub (ht.const_mul 2)
  rw [show (∫ x, ‖G x‖ ^ 2) + (∫ x, ‖G x‖ ^ 2) - 2 * (∫ x, ‖G x‖ ^ 2) = 0 by ring] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  have hsum : Integrable (fun x => ‖F n x‖ ^ 2 + ‖G x‖ ^ 2) := (hF2 n).add hG2
  have hprod : Integrable (fun x => 2 * H n x) := (hi.mono' (hm n) (hbound n)).const_mul 2
  rw [← integral_add (hF2 n) hG2, ← integral_const_mul, ← integral_sub hsum hprod]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by simp only [H, Complex.sq_norm, Complex.normSq_sub]

/- 在固定窗口的左端取宽度 w 的平台，再用宽度 w 线性降至零。
   任意左端点网格都能采到至少 w 的能量。 -/
def pulse (a w y : ℝ) : ℂ := ↑(min 1 (max 0 ((a + 2 * w - y) / w)))

lemma pulse_energy (a : ℝ) {L w : ℝ} (hL : 0 < L) (hw : 0 < w) (hl : w ≤ L)
    (hn : 0 < N) :
    w ≤ L / N * ∑ i : Fin N, ‖pulse a w (a + i.val * (L / N))‖ ^ 2 := by
  let d := L / N
  have hd : 0 < d := by unfold d; positivity
  have hN : (N : ℝ) * d = L := by unfold d; field_simp
  let k := ⌈w / d⌉₊
  have hk : k ≤ N := Nat.ceil_le.mpr ((div_le_iff₀ hd).mpr (hl.trans_eq hN.symm))
  let g := fun i : ℕ => ‖pulse a w (a + i * d)‖ ^ 2
  have hsum : (k : ℝ) ≤ ∑ i ∈ Finset.range N, g i := by
    calc
      _ = ∑ _i ∈ Finset.range k, (1 : ℝ) := by simp
      _ ≤ ∑ i ∈ Finset.range k, g i := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' : (i : ℝ) < w / d := Nat.lt_ceil.mp (Finset.mem_range.mp hi : i < k)
        have ha : 1 ≤ (a + 2 * w - (a + i * d)) / w := by
          rw [le_div_iff₀ hw]; linarith [(lt_div_iff₀ hd).mp hi']
        unfold g pulse
        rw [min_eq_left (ha.trans (le_max_right 0 _))]
        simp
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
        (fun _ _ _ => sq_nonneg _)
  change w ≤ d * ∑ i : Fin N, g i.val
  rw [Fin.sum_univ_eq_sum_range g]
  have hkw : w ≤ (k : ℝ) * d := (div_le_iff₀ hd).mp (Nat.le_ceil _)
  rw [mul_comm] at hkw
  exact hkw.trans (mul_le_mul_of_nonneg_left hsum hd.le)

lemma pulse_output (far : Bool) (s a x : ℝ) {L w : ℝ} (hw : 0 < w) (hl : 2*w ≤ L) :
    ‖∫ y in a..a+L, kernel far s x y * pulse a w y‖ ≤ (√s)⁻¹ * (2*w) := by
  let F := fun y => kernel far s x y * pulse a w y
  have hF : Continuous F := by
    unfold F kernel phase angle pulse
    split <;> fun_prop
  have hz : (∫ y in a+2*w..a+L, F y) = 0 := by
    have he : EqOn F (fun _ => (0 : ℂ)) (uIcc (a+2*w) (a+L)) := by
      rw [uIcc_of_le (by linarith : a+2*w ≤ a+L)]
      intro y hy
      have hh : (a + 2 * w - y) / w ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy.1) hw.le
      simp [F, pulse, max_eq_left hh]
    rw [intervalIntegral.integral_congr he]
    simp
  change ‖∫ y in a..a+L, F y‖ ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable a (a+2*w)) (hF.intervalIntegrable (a+2*w) (a+L)), hz, add_zero]
  have h (y : ℝ) : ‖F y‖ ≤ (√s)⁻¹ := by
    have h1 : ‖pulse a w y‖ ≤ 1 := by
      rw [pulse, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact min_le_left _ _
    unfold F
    rw [norm_mul, kernel_norm]
    exact mul_le_of_le_one_right (by positivity) h1
  simpa only [add_sub_cancel_left, abs_of_pos (by positivity : 0 < 2*w)] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a+2*w)
      (f := F) (C := (√s)⁻¹) (fun y _ => h y))

lemma error_bound (u v : Fin N → ℂ) (B : ℝ) (hv : ∀ i, ‖v i‖ ≤ B) :
    ∑ i, ‖u i‖ ^ 2 ≤ 2 * ∑ i, ‖u i - v i‖ ^ 2 + N * (2 * B ^ 2) := by
  calc
    _ ≤ ∑ i, (2 * ‖u i - v i‖ ^ 2 + 2 * B ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      have h := (norm_sub_le (u i - v i) (-v i))
      rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at h
      have hu := pow_le_pow_left₀ (norm_nonneg _) (h.trans (add_le_add_right (hv i) _)) 2
      nlinarith [sq_nonneg (‖u i - v i‖ - B)]
    _ = _ := by simp [Finset.sum_add_distrib, Finset.mul_sum]

lemma fixed_window (far : Bool) (hs : 0 < s) (a L : ℝ) (hL : 0 < L) :
    ∃ (f : ℝ → ℂ) (ε : ℝ), Continuous f ∧ 0 < ε ∧
      ∀ N : ℕ, 0 < N → ∀ U : Matrix (Fin N) (Fin N) ℂ, U.conjTranspose * U = 1 →
        ε ≤ fixedError far s a L f N U := by
  let w := min (L / 2) (s / (16 * L))
  have hw : 0 < w := by unfold w; positivity
  have hl : 2 * w ≤ L := by linarith [show w ≤ L / 2 from min_le_left _ _]
  let B := (√s)⁻¹ * (2*w)
  have hb : L * (2 * B ^ 2) ≤ w / 2 := by
    have h := (le_div_iff₀ (show 0 < 16 * L by positivity)).mp
      (show w ≤ s / (16 * L) from min_le_right _ _)
    unfold B
    rw [mul_pow, inv_pow, Real.sq_sqrt hs.le]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right h hw.le]
  refine ⟨pulse a w, w / 4, by unfold pulse; fun_prop, by positivity, ?_⟩
  intro n hn U hu
  let p := fun i : Fin n => a + i.val * (L / n)
  let u := U.mulVec fun i => pulse a w (p i)
  let v := fun i => ∫ y in a..a+L, kernel far s (p i) y * pulse a w y
  have h1 : w ≤ L / n * ∑ i, ‖u i‖ ^ 2 := by
    unfold u
    rw [finite_power _ hu]
    exact pulse_energy a hL hw (by linarith) hn
  have h2 := error_bound u v B (fun i => pulse_output far s a (p i) hw hl)
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ L / n))
  rw [mul_add, ← mul_assoc (L / n) (n : ℝ), div_mul_cancel₀ _ (by positivity)] at h3
  change w / 4 ≤ L / n * ∑ i, ‖u i - v i‖ ^ 2
  linarith

end FresnelGrid

open FresnelGrid

theorem OMA.solution : type_of% @OMA.S_mo_479056_c2.main := by
  intro far s hs
  refine ⟨fun _ hn => unitary_grid far hs hn, local_limit far hs, ?_, fixed_window far hs⟩
  intro f hf hc
  obtain ⟨hg, hg1, hg2, hpow⟩ := continuum far hs f hf hc
  apply strong_limit (field far s f) (propagated far s f) _ _ hg hg1 hg2
    (field_bound far hs f hf.continuous hc)
    (fun x => local_limit far hs f hf.continuous hc x _ tendsto_const_nhds)
  · rw [hpow]
    exact power_limit far hs f hf.continuous hc
  · intro n
    exact step_int s ((propagator far s n).mulVec fun i => f (point s n i))
  · intro n
    change Integrable (fun x => ‖stepFn s ((propagator far s n).mulVec
      (fun i => f (point s n i))) x‖ ^ 2)
    rw [step_power hs]
    exact step_int _ _

