import OMAStatements.S_mo_466716_c2

-- Upstream: lefttosolve statements/mo-466716-c2.lean (declaration OMA.S_mo_466716_c2.main)
-- Credit: @TataSatyaPratheek
-- Proof (Picard contraction; the route outlined in the report #352688): with M = ∫_(0,1] ‖k‖ and
-- T = 1/(2(M+1)), the map Φ φ (t) = z - i ∫_0^t g_φ, g_φ(τ) = ∫_0^τ k(s) φ(τ - s) ds, is a
-- 1/2-contraction of C([0, T], ℂ); g_φ is continuous by dominated convergence (bound ‖k‖ ‖φ‖), so
-- the fixed point is differentiable on (0, T) with i ψ' = g_ψ by the fundamental theorem of calculus.

namespace OMA.S_mo_466716_c2.Pf

open MeasureTheory Set Filter Topology

variable {k : ℝ → ℂ}

/-- the memory integrand, cut off at the lag `τ`, on the lag window `(0, 1]` -/
noncomputable def F (k φ : ℝ → ℂ) (τ : ℝ) : ℝ → ℂ :=
  (Iic τ).indicator (fun s => k s * φ (τ - s))

/-- the memory integral as an integral over `(0, 1]` -/
noncomputable def G (k φ : ℝ → ℂ) (τ : ℝ) : ℂ := ∫ s in Ioc (0 : ℝ) 1, F k φ τ s

lemma k_int (hk : LocallyIntegrable k) : IntegrableOn k (Ioc (0 : ℝ) 1) :=
  (hk.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self

lemma F_aesm (hk : LocallyIntegrable k) {φ : ℝ → ℂ} (hφ : Continuous φ) (τ : ℝ) :
    AEStronglyMeasurable (F k φ τ) (volume.restrict (Ioc (0 : ℝ) 1)) :=
  ((k_int hk).aestronglyMeasurable.mul
    (hφ.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).indicator measurableSet_Iic

lemma F_norm_le {φ : ℝ → ℂ} {B : ℝ} (hB : ∀ x, ‖φ x‖ ≤ B) (τ s : ℝ) :
    ‖F k φ τ s‖ ≤ ‖k s‖ * B := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  unfold F
  by_cases h : s ∈ Iic τ
  · rw [indicator_of_mem h, norm_mul]
    exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
  · rw [indicator_of_notMem h, norm_zero]; positivity

lemma F_int (hk : LocallyIntegrable k) {φ : ℝ → ℂ} (hφ : Continuous φ) {B : ℝ}
    (hB : ∀ x, ‖φ x‖ ≤ B) (τ : ℝ) :
    Integrable (F k φ τ) (volume.restrict (Ioc (0 : ℝ) 1)) := by
  refine Integrable.mono' ((k_int hk).norm.mul_const B) (F_aesm hk hφ τ) ?_
  exact Eventually.of_forall (fun s => F_norm_le hB τ s)

lemma G_cont (hk : LocallyIntegrable k) {φ : ℝ → ℂ} (hφ : Continuous φ) {B : ℝ}
    (hB : ∀ x, ‖φ x‖ ≤ B) : Continuous (G k φ) := by
  rw [continuous_iff_continuousAt]
  intro τ₀
  apply continuousAt_of_dominated (bound := fun s => ‖k s‖ * B)
  · exact Eventually.of_forall (fun τ => F_aesm hk hφ τ)
  · exact Eventually.of_forall (fun τ => Eventually.of_forall (fun s => F_norm_le hB τ s))
  · exact (k_int hk).norm.mul_const B
  · have hne : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) 1)), s ≠ τ₀ := by
      apply ae_restrict_of_ae
      have : volume ({τ₀} : Set ℝ) = 0 := measure_singleton τ₀
      exact measure_eq_zero_iff_ae_notMem.mp this
    filter_upwards [hne] with s hs
    rcases lt_or_gt_of_ne hs with h | h
    · -- s < τ₀ : eventually the integrand is k s * φ (τ - s)
      have hc : ContinuousAt (fun τ => k s * φ (τ - s)) τ₀ :=
        (continuous_const.mul (hφ.comp (continuous_id.sub continuous_const))).continuousAt
      refine hc.congr ?_
      filter_upwards [Ioi_mem_nhds h] with τ hτ
      unfold F
      rw [indicator_of_mem (show s ∈ Iic τ from mem_Iic.mpr (le_of_lt hτ))]
    · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [Iio_mem_nhds h] with τ hτ
      unfold F
      rw [indicator_of_notMem (show s ∉ Iic τ from fun h' => absurd (mem_Iic.mp h') (not_le.mpr hτ))]

lemma G_sub_norm (hk : LocallyIntegrable k) {φ₁ φ₂ : ℝ → ℂ} (h₁ : Continuous φ₁)
    (h₂ : Continuous φ₂) {B₁ B₂ B : ℝ} (hB₁ : ∀ x, ‖φ₁ x‖ ≤ B₁) (hB₂ : ∀ x, ‖φ₂ x‖ ≤ B₂)
    (hB : ∀ x, ‖φ₁ x - φ₂ x‖ ≤ B) (τ : ℝ) :
    ‖G k φ₁ τ - G k φ₂ τ‖ ≤ (∫ s in Ioc (0 : ℝ) 1, ‖k s‖) * B := by
  unfold G
  rw [← integral_sub (F_int hk h₁ hB₁ τ) (F_int hk h₂ hB₂ τ), ← integral_mul_const]
  apply norm_integral_le_of_norm_le ((k_int hk).norm.mul_const B)
  refine Eventually.of_forall (fun s => ?_)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  unfold F
  by_cases h : s ∈ Iic τ
  · rw [indicator_of_mem h, indicator_of_mem h, ← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
  · rw [indicator_of_notMem h, indicator_of_notMem h, sub_zero, norm_zero]; positivity

lemma G_eq (φ : ℝ → ℂ) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    G k φ τ = ∫ s in (0 : ℝ)..τ, k s * φ (τ - s) := by
  unfold G F
  have hs : Ioc (0 : ℝ) 1 ∩ Iic τ = Ioc 0 τ := by
    ext s
    simp only [mem_inter_iff, mem_Ioc, mem_Iic]
    constructor
    · rintro ⟨⟨a, -⟩, b⟩; exact ⟨a, b⟩
    · rintro ⟨a, b⟩; exact ⟨⟨a, b.trans h1⟩, b⟩
  rw [setIntegral_indicator measurableSet_Iic, intervalIntegral.integral_of_le h0, hs]

lemma stmt_int (hk : LocallyIntegrable k) {φ : ℝ → ℂ} (hφ : Continuous φ) {B : ℝ}
    (hB : ∀ x, ‖φ x‖ ≤ B) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s => k s * φ (t - s)) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  have hk' : IntegrableOn k (Ioc 0 t) :=
    (hk.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self
  exact hk'.mul_bdd (hφ.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (Eventually.of_forall (fun s => hB _))

end OMA.S_mo_466716_c2.Pf

open MeasureTheory Set Filter Topology OMA.S_mo_466716_c2.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_466716_c2.main := by
  intro k z hk
  set M : ℝ := ∫ s in Ioc (0 : ℝ) 1, ‖k s‖ with hM
  have hM0 : 0 ≤ M := integral_nonneg (fun s => norm_nonneg (k s))
  set T : ℝ := 1 / (2 * (M + 1)) with hT
  have hT0 : 0 < T := by positivity
  have hT1 : T ≤ 1 / 2 := by
    rw [hT]; apply one_div_le_one_div_of_le (by norm_num); linarith
  have hTM : T * M ≤ 1 / 2 := by
    rw [hT, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  let ext : C(Icc (0 : ℝ) T, ℂ) → ℝ → ℂ := fun φ t => φ (projIcc 0 T hT0.le t)
  have ext_cont : ∀ φ, Continuous (ext φ) := fun φ => φ.continuous.comp continuous_projIcc
  have ext_bdd : ∀ φ, ∀ x, ‖ext φ x‖ ≤ ‖φ‖ := fun φ x => φ.norm_coe_le_norm _
  have ext_sub : ∀ φ₁ φ₂ : C(Icc (0 : ℝ) T, ℂ), ∀ x, ‖ext φ₁ x - ext φ₂ x‖ ≤ dist φ₁ φ₂ := by
    intro φ₁ φ₂ x
    rw [dist_eq_norm]
    have := (φ₁ - φ₂).norm_coe_le_norm (projIcc 0 T hT0.le x)
    simpa using this
  have Gc : ∀ φ, Continuous (G k (ext φ)) := fun φ => G_cont hk (ext_cont φ) (ext_bdd φ)
  let Φ : C(Icc (0 : ℝ) T, ℂ) → C(Icc (0 : ℝ) T, ℂ) := fun φ =>
    ⟨fun t => z - Complex.I * ∫ τ in (0 : ℝ)..(t : ℝ), G k (ext φ) τ,
      continuous_const.sub (continuous_const.mul
        ((intervalIntegral.continuous_primitive (fun a b => (Gc φ).intervalIntegrable a b) 0).comp
          continuous_subtype_val))⟩
  have hΦ : ContractingWith (1 / 2 : NNReal) Φ := by
    constructor
    · rw [← NNReal.coe_lt_coe]; norm_num
    · apply LipschitzWith.of_dist_le_mul
      intro φ₁ φ₂
      have hd : 0 ≤ dist φ₁ φ₂ := dist_nonneg
      rw [ContinuousMap.dist_le (by positivity)]
      intro t
      rw [dist_eq_norm]
      show ‖(z - Complex.I * ∫ τ in (0 : ℝ)..(t : ℝ), G k (ext φ₁) τ) -
        (z - Complex.I * ∫ τ in (0 : ℝ)..(t : ℝ), G k (ext φ₂) τ)‖ ≤ _
      have e : ∀ a b : ℂ, (z - Complex.I * a) - (z - Complex.I * b) = -Complex.I * (a - b) := by
        intro a b; ring
      rw [e, norm_mul, norm_neg, Complex.norm_I, one_mul,
        ← intervalIntegral.integral_sub ((Gc φ₁).intervalIntegrable _ _)
          ((Gc φ₂).intervalIntegrable _ _)]
      have ht : |(t : ℝ) - 0| ≤ T := by
        rw [sub_zero, abs_of_nonneg t.2.1]; exact t.2.2
      calc ‖∫ τ in (0 : ℝ)..(t : ℝ), (G k (ext φ₁) τ - G k (ext φ₂) τ)‖
          ≤ (M * dist φ₁ φ₂) * |(t : ℝ) - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const (fun τ _ =>
              G_sub_norm hk (ext_cont φ₁) (ext_cont φ₂) (ext_bdd φ₁) (ext_bdd φ₂)
                (ext_sub φ₁ φ₂) τ)
        _ ≤ (M * dist φ₁ φ₂) * T := mul_le_mul_of_nonneg_left ht (by positivity)
        _ = (T * M) * dist φ₁ φ₂ := by ring
        _ ≤ (1 / 2) * dist φ₁ φ₂ := mul_le_mul_of_nonneg_right hTM hd
        _ = ((1 / 2 : NNReal) : ℝ) * dist φ₁ φ₂ := by norm_num
  set ψ₀ := ContractingWith.fixedPoint Φ hΦ with hψ₀
  have hfix : Φ ψ₀ = ψ₀ := ContractingWith.fixedPoint_isFixedPt hΦ
  have hψ : ∀ t ∈ Icc 0 T, ext ψ₀ t = z - Complex.I * ∫ τ in (0 : ℝ)..t, G k (ext ψ₀) τ := by
    intro t ht
    have h1 : ext ψ₀ t = Φ ψ₀ (projIcc 0 T hT0.le t) := by rw [hfix]
    rw [h1]
    show z - Complex.I * ∫ τ in (0 : ℝ)..((projIcc 0 T hT0.le t : Icc (0 : ℝ) T) : ℝ),
      G k (ext ψ₀) τ = _
    rw [projIcc_of_mem _ ht]
  refine ⟨T, ext ψ₀, hT0, ?_, (ext_cont ψ₀).continuousOn, ?_⟩
  · rw [hψ 0 ⟨le_rfl, hT0.le⟩, intervalIntegral.integral_same, mul_zero, sub_zero]
  · intro t ht
    have ht1 : t ≤ 1 := by linarith [ht.2]
    refine ⟨stmt_int hk (ext_cont ψ₀) (ext_bdd ψ₀) ht.1.le, -Complex.I * G k (ext ψ₀) t, ?_, ?_⟩
    · have hd : HasDerivAt (fun u => z - Complex.I * ∫ τ in (0 : ℝ)..u, G k (ext ψ₀) τ)
          (-Complex.I * G k (ext ψ₀) t) t := by
        have h1 := ((Gc ψ₀).integral_hasStrictDerivAt 0 t).hasDerivAt
        have h2 : HasDerivAt (fun u => z - Complex.I * ∫ τ in (0 : ℝ)..u, G k (ext ψ₀) τ)
            (0 - Complex.I * G k (ext ψ₀) t) t := (hasDerivAt_const t z).sub (h1.const_mul Complex.I)
        rwa [zero_sub, ← neg_mul] at h2
      apply hd.congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
      exact hψ u (Ioo_subset_Icc_self hu)
    · rw [G_eq (ext ψ₀) ht.1.le ht1, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
