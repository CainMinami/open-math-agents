import OMAStatements.S_mo_303313_c2

open MeasureTheory Filter
open scoped ContDiff Topology
open OMA.S_mo_303313_c2

namespace ContinuousSobolev

variable {n : ℕ} {Ω : Set (Space n)}

private structure SmoothPair (u : Data Ω) (f : Space n → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f
  value : u.fst =ᵐ[volume.restrict Ω] f
  diff : u.snd =ᵐ[volume.restrict Ω] fderiv ℝ f

private theorem SmoothPair.mem {u : Data Ω} {f : Space n → ℝ} (h : SmoothPair u f) :
    u ∈ H Ω := by
  refine ⟨?_, f, h.smooth.continuous.continuousOn, h.value⟩
  intro φ hφ kφ sφ v
  have cf := h.smooth.continuous
  have df := h.smooth.continuous_fderiv (by simp)
  have dφ := hφ.continuous_fderiv (by simp)
  have left : (∫ x in Ω, u.fst x * fderiv ℝ φ x v) =
      ∫ x, f x * fderiv ℝ φ x v := by
    refine (integral_congr_ae ?_).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω)
        (f := fun x => f x * fderiv ℝ φ x v) ?_)
    · filter_upwards [h.value] with x hx using congrArg (· * fderiv ℝ φ x v) hx
    · intro x hx
      have hz : fderiv ℝ φ x = 0 := image_eq_zero_of_notMem_tsupport
        (fun hmem => hx (sφ (tsupport_fderiv_subset ℝ hmem)))
      simp [hz]
  have right : (∫ x in Ω, u.snd x v * φ x) =
      ∫ x, fderiv ℝ f x v * φ x := by
    refine (integral_congr_ae ?_).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω)
        (f := fun x => fderiv ℝ f x v * φ x) ?_)
    · filter_upwards [h.diff] with x hx
      simp only [hx]
    · intro x hx
      rw [image_eq_zero_of_notMem_tsupport (f := φ) (fun hm => hx (sφ hm)), mul_zero]
  rw [left, right]
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact ((df.clm_apply continuous_const).mul hφ.continuous).integrable_of_hasCompactSupport
      (kφ.mul_left (f := fun x => fderiv ℝ f x v))
  · exact (cf.mul (dφ.clm_apply continuous_const)).integrable_of_hasCompactSupport
      (h.compact.mul_right (f' := fun x => fderiv ℝ φ x v))
  · exact (cf.mul hφ.continuous).integrable_of_hasCompactSupport
      (h.compact.mul_right (f' := φ))
  · exact fun x _ => h.smooth.differentiable (by simp) x
  · exact fun x _ => hφ.differentiable (by simp) x

private theorem SmoothPair.add {u w : Data Ω} {f g : Space n → ℝ}
    (h : SmoothPair u f) (k : SmoothPair w g) : SmoothPair (u + w) (f + g) := by
  refine ⟨h.smooth.add k.smooth, h.compact.add k.compact, ?_, ?_⟩
  · rw [WithLp.add_fst]
    exact (Lp.coeFn_add _ _).trans (h.value.add k.value)
  · rw [WithLp.add_snd]
    refine (Lp.coeFn_add _ _).trans ((h.diff.add k.diff).trans ?_)
    exact Eventually.of_forall fun x =>
      (fderiv_add (h.smooth.differentiable (by simp) x)
        (k.smooth.differentiable (by simp) x)).symm

private theorem SmoothPair.zero : SmoothPair (0 : Data Ω) 0 := by
  refine ⟨contDiff_const, HasCompactSupport.zero, Lp.coeFn_zero _ _ _, ?_⟩
  rw [WithLp.zero_snd]
  simpa using (Lp.coeFn_zero (Space n →L[ℝ] ℝ) 2 (volume.restrict Ω))

private lemma restrict_sq {F : Type} [NormedAddCommGroup F] {g : Space n → F}
    (hg : MemLp g 2 volume) :
    ‖(hg.restrict Ω).toLp g‖ ^ 2 ≤ ∫ x, ‖g x‖ ^ 2 := by
  rw [Lp.norm_toLp]
  have h := ENNReal.toReal_mono hg.2.ne
    (eLpNorm_mono_measure (p := 2) g (Measure.restrict_le_self (s := Ω)))
  refine (pow_le_pow_left₀ ENNReal.toReal_nonneg h 2).trans_eq ?_
  rw [hg.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  exact Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)

private theorem realize (Ω : Set (Space n)) (f : Space n → ℝ)
    (hf : ContDiff ℝ ∞ f) (kf : HasCompactSupport f) :
    ∃ u : Data Ω, SmoothPair u f ∧ ‖u‖ ^ 2 ≤
      (∫ x, ‖f x‖ ^ 2) + ∫ x, ‖fderiv ℝ f x‖ ^ 2 := by
  have h₀ : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport kf
  have h₁ : MemLp (fderiv ℝ f) 2 volume :=
    (hf.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (kf.fderiv ℝ)
  refine ⟨WithLp.toLp 2 ((h₀.restrict Ω).toLp f, (h₁.restrict Ω).toLp (fderiv ℝ f)),
    ⟨hf, kf, (h₀.restrict Ω).coeFn_toLp, (h₁.restrict Ω).coeFn_toLp⟩, ?_⟩
  rw [WithLp.prod_norm_sq_eq_of_L2]
  exact add_le_add (restrict_sq (Ω := Ω) h₀) (restrict_sq (Ω := Ω) h₁)

private lemma scaleIntegral (g : Space n → ℝ) (a : Space n) {r : ℝ} (hr : 0 ≤ r) :
    (∫ x, g (r • (x - a))) = (r ^ n)⁻¹ * ∫ x, g x := by
  rw [integral_sub_right_eq_self (fun y => g (r • y)) a,
    Measure.integral_comp_smul_of_nonneg volume g r (hR := hr)]
  simp [Space]

private lemma scaleDiff (g : Space n → ℝ) (a x : Space n) (r : ℝ) :
    fderiv ℝ (fun y => g (r • (y - a))) x = r • fderiv ℝ g (r • (x - a)) := by
  rw [fderiv_comp_sub (f := fun y => g (r • y)) a, fderiv_comp_smul]

private lemma energy (hn : 3 ≤ n) (g : Space n → ℝ) (a : Space n) {r : ℝ} (hr : 1 ≤ r) :
    let f := fun x => g (r • (x - a))
    (∫ x, ‖f x‖ ^ 2) + (∫ x, ‖fderiv ℝ f x‖ ^ 2) ≤
    r⁻¹ * ((∫ x, ‖g x‖ ^ 2) + ∫ x, ‖fderiv ℝ g x‖ ^ 2) := by
  dsimp only
  have hp : 0 < r := by linarith
  simp only [scaleDiff, norm_smul, Real.norm_of_nonneg hp.le, mul_pow]
  rw [integral_const_mul, scaleIntegral (fun x => ‖g x‖ ^ 2) a hp.le,
    scaleIntegral (fun x => ‖fderiv ℝ g x‖ ^ 2) a hp.le, ← mul_assoc, mul_add]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right
      (inv_anti₀ hp (le_self_pow₀ hr (by omega : n ≠ 0))) (integral_nonneg fun x => sq_nonneg _)
  · refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun x => sq_nonneg _)
    rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) hp, one_mul]
    exact (pow_succ r 2).symm.le.trans (pow_le_pow_right₀ hr hn)

/- 每个凸起在 a 处取值 1。缩放因子为 4^k，故其 H¹ 范数至多为 C / 2^k。 -/
private theorem bumps (hn : 3 ≤ n) (Ω : Set (Space n)) (a : Space n) :
    ∃ (v : ℕ → Data Ω) (g : ℕ → Space n → ℝ), Summable (fun k => ‖v k‖) ∧
      ∀ k, SmoothPair (v k) (g k) ∧ g k a = 1 ∧ ∀ x, 0 ≤ g k x := by
  let b : ContDiffBump (0 : Space n) := ⟨1, 2, by norm_num, by norm_num⟩
  let E := (∫ x, ‖b x‖ ^ 2) + ∫ x, ‖fderiv ℝ b x‖ ^ 2
  have hE : 0 ≤ E := add_nonneg (integral_nonneg fun x => sq_nonneg _)
    (integral_nonneg fun x => sq_nonneg _)
  let r (k : ℕ) := ((2 : ℝ) ^ k) ^ 2
  have hr (k : ℕ) : 1 ≤ r k := one_le_pow₀ (one_le_pow₀ (by norm_num))
  let g (k : ℕ) (x : Space n) := b (r k • (x - a))
  have hg (k : ℕ) : ContDiff ℝ ∞ (g k) :=
    b.contDiff.comp (show ContDiff ℝ ∞ (fun x : Space n => r k • (x - a)) by fun_prop)
  have kg (k : ℕ) : HasCompactSupport (g k) := by
    have hk : r k ≠ 0 := (zero_lt_one.trans_le (hr k)).ne'
    exact (b.hasCompactSupport.comp_smul hk).comp_homeomorph (Homeomorph.subRight a)
  choose v hv hnorm using fun k => realize Ω (g k) (hg k) (kg k)
  refine ⟨v, g, ?_, fun k => ⟨hv k, ?_, fun x => b.nonneg⟩⟩
  · have hs := (summable_geometric_of_lt_one (by norm_num : 0 ≤ (2 : ℝ)⁻¹)
      (by norm_num)).mul_right (Real.sqrt E)
    refine hs.of_nonneg_of_le (fun k => norm_nonneg _) ?_
    intro k
    apply le_of_sq_le_sq _ (by positivity)
    refine (hnorm k).trans ((energy hn b a (hr k)).trans_eq ?_)
    rw [mul_pow, Real.sq_sqrt hE, inv_pow, inv_pow]
  · simp only [g, sub_self, smul_zero]
    exact b.eventuallyEq_one.eq_of_nhds

/- L² 的序关系在极限下封闭。连续代表之间的几乎处处不等式在开集上处处成立。 -/
private lemma noLimit (hΩ : IsOpen Ω) {a : Space n} (ha : a ∈ Ω)
    {u : ℕ → Data Ω} {f : ℕ → Space n → ℝ} (h : ∀ k, SmoothPair (u k) (f k))
    (hm : Monotone fun k => (u k).fst) (hd : Tendsto (fun k => f k a) atTop atTop) :
    ¬ ∃ w ∈ H Ω, Tendsto u atTop (𝓝 w) := by
  rintro ⟨w, ⟨_, g, hg, hw⟩, ht⟩
  obtain ⟨k, hk⟩ := (hd.eventually (eventually_gt_atTop (g a))).exists
  have hlim : Tendsto (fun j => (u j).fst) atTop (𝓝 w.fst) :=
    ((WithLp.continuous_fst 2 _ _).tendsto w).comp ht
  have hle : (u k).fst ≤ w.fst :=
    ge_of_tendsto hlim ((eventually_ge_atTop k).mono fun j hj => hm hj)
  have he : (fun x => min (f k x) (g x)) =ᵐ[volume.restrict Ω] f k := by
    filter_upwards [(Lp.coeFn_le _ _).mpr hle, (h k).value, hw] with x hx h₁ h₂
    apply min_eq_left
    simpa only [h₁, h₂] using hx
  have heq := Measure.eqOn_open_of_ae_eq he hΩ
    ((h k).smooth.continuous.continuousOn.inf hg) (h k).smooth.continuous.continuousOn ha
  exact (not_le_of_gt hk) (min_eq_left_iff.mp heq)

private theorem witness (hn : 3 ≤ n) (hΩ : IsOpen Ω) {a : Space n} (ha : a ∈ Ω) :
    ∃ (u : ℕ → Data Ω) (f : ℕ → Space n → ℝ),
      (∀ k, u k ∈ H Ω ∧ ContDiff ℝ ∞ (f k) ∧ HasCompactSupport (f k) ∧
        (u k).fst =ᵐ[volume.restrict Ω] f k) ∧
      CauchySeq u ∧ Tendsto (fun k => f k a) atTop atTop ∧
      ¬ ∃ w ∈ H Ω, Tendsto u atTop (𝓝 w) := by
  obtain ⟨v, g, hs, hv⟩ := bumps hn Ω a
  let u (k : ℕ) := ∑ j ∈ Finset.range k, v j
  let f (k : ℕ) := ∑ j ∈ Finset.range k, g j
  have hu (k : ℕ) : u (k + 1) = u k + v k := Finset.sum_range_succ v k
  have hf (k : ℕ) : f (k + 1) = f k + g k := Finset.sum_range_succ g k
  have h (k : ℕ) : SmoothPair (u k) (f k) := by
    induction k with
    | zero => simpa [u, f] using (SmoothPair.zero (Ω := Ω))
    | succ k ih => rw [hu, hf]; exact ih.add (hv k).1
  have hc : CauchySeq u := by
    apply cauchySeq_of_summable_dist
    have hd (k : ℕ) : dist (u k) (u k.succ) = ‖v k‖ := by
      rw [hu, dist_comm, dist_eq_norm, add_sub_cancel_left]
    simp_rw [hd]
    exact hs
  have hd : Tendsto (fun k => f k a) atTop atTop := by
    have hfa (k : ℕ) : f k a = k := by
      induction k with
      | zero => simp [f]
      | succ k ih => rw [hf, Pi.add_apply, ih, (hv k).2.1, Nat.cast_succ]
    simp_rw [hfa]
    exact tendsto_natCast_atTop_atTop
  have hm : Monotone fun k => (u k).fst := by
    apply monotone_nat_of_le_succ
    intro k
    rw [hu, WithLp.add_fst]
    apply le_add_of_nonneg_right
    rw [← Lp.coeFn_nonneg]
    filter_upwards [(hv k).1.value] with x hx
    exact (hv k).2.2 x |>.trans_eq hx.symm
  exact ⟨u, f, fun k => ⟨(h k).mem, (h k).smooth, (h k).compact, (h k).value⟩,
    hc, hd, noLimit hΩ ha h hm hd⟩

end ContinuousSobolev

theorem OMA.solution : type_of% @OMA.S_mo_303313_c2.main := by
  intro n hn Ω hΩ hne
  refine ⟨?_, fun _ ha => ContinuousSobolev.witness hn hΩ ha⟩
  intro hc
  obtain ⟨a, ha⟩ := hne
  obtain ⟨u, f, hu, hcu, _, hno⟩ := ContinuousSobolev.witness hn hΩ ha
  exact hno (cauchySeq_tendsto_of_isComplete hc (fun k => (hu k).1) hcu)

