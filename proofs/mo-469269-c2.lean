import OMAStatements.S_mo_469269_c2
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate Topology
open OMA.S_mo_469269_c2
noncomputable section

local instance (d : ℕ) : MeasurableSpace (Signal d) := signalBorel d

namespace OMA.S_mo_469269_c2
variable {d : ℕ}

local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
local instance : BorelSpace (Signal d) := ⟨rfl⟩

private lemma pairing_le (ψ : Test d) (φ : Signal d) : pairing ψ φ ≤ mass φ := by
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_ae ?_)
  have h : eLpNormEssSup ψ.val volume = 1 := by
    rw [← eLpNorm_exponent_top, ← Lp.enorm_def, ← ofReal_norm, ψ.property]
    simp
  filter_upwards [ae_le_eLpNormEssSup (f := ψ.val) (μ := volume)] with x hx
  rw [enorm_mul]
  exact mul_le_of_le_one_left' (hx.trans_eq h)

private def phase (z : ℂ) : ℂ := if z = 0 then 1 else z / (‖z‖ : ℂ)

private lemma phase_meas : Measurable phase := by
  unfold phase
  exact Measurable.ite (measurableSet_singleton (0 : ℂ)) measurable_const
    (measurable_id.div measurable_id.norm.complex_ofReal)

private lemma phase_norm (z : ℂ) : ‖phase z‖ = 1 := by
  by_cases h : z = 0
  · simp [phase, h]
  · simp [phase, h]

private lemma phase_mul (z : ℂ) : conj (phase z) * z = (‖z‖ : ℂ) := by
  by_cases h : z = 0
  · simp [h]
  rw [phase, if_neg h, map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div,
    mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow,
    sq, mul_div_cancel_right₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr h)]

private lemma ball_test (φ : Signal d) (s : Set (Space d)) (hs : MeasurableSet s)
    (hpos : volume s ≠ 0) (hfin : volume s ≠ ∞) :
    ∃ ψ : Test d, Continuous (pairing ψ) ∧
      pairing ψ φ = ∫⁻ x in s, ‖fourier φ x‖ₑ := by
  let f := fourier φ
  let g : Space d → ℂ := s.indicator (fun x => phase (f x))
  let u : Space d → ℂ := fun x => conj (g x)
  have hg : Measurable g :=
    (phase_meas.comp (Lp.stronglyMeasurable f).measurable).indicator hs
  have hu : Measurable u := Complex.continuous_conj.measurable.comp hg
  have gn : ∀ x, ‖g x‖ = ‖s.indicator (fun _ => (1 : ℂ)) x‖ := by
    intro x
    by_cases h : x ∈ s <;> simp [g, h, phase_norm]
  have un : ∀ᵐ x ∂volume, ‖u x‖ = ‖s.indicator (fun _ => (1 : ℂ)) x‖ := by
    exact Eventually.of_forall fun x => by simp only [u, RCLike.norm_conj, gn]
  have g2 : MemLp g 2 volume :=
    (memLp_indicator_const 2 hs (1 : ℂ) (Or.inr hfin)).mono
      hg.aestronglyMeasurable (Eventually.of_forall fun x => (gn x).le)
  have ut : MemLp u ∞ volume :=
    (memLp_indicator_const ∞ hs (1 : ℂ) (Or.inr hfin)).mono
      hu.aestronglyMeasurable (un.mono fun _ h => h.le)
  have hn : ‖ut.toLp u‖ = 1 := by
    rw [Lp.norm_toLp, eLpNorm_congr_norm_ae un,
      eLpNorm_indicator_const' hs hpos ENNReal.top_ne_zero]
    simp
  let ψ : Test d := ⟨ut.toLp u, hn⟩
  refine ⟨ψ, ?_, ?_⟩
  · have heq : pairing ψ = fun y => ‖⟪g2.toLp g, fourier y⟫_ℂ‖ₑ := by
      funext y
      rw [pairing, L2.inner_def]
      congr 1
      apply integral_congr_ae
      filter_upwards [ut.coeFn_toLp, g2.coeFn_toLp] with x hx hy
      change ut.toLp u x * _ = _
      rw [hx, RCLike.inner_apply, hy, mul_comm]
    rw [heq]
    exact (continuous_const.inner (Lp.fourierTransformₗᵢ (Space d) ℂ).continuous).enorm
  · have heq : (∫ x, ψ.val x * f x) = ∫ x in s, (‖f x‖ : ℂ) := by
      rw [← integral_indicator hs]
      apply integral_congr_ae
      filter_upwards [ut.coeFn_toLp] with x hx
      change ut.toLp u x * _ = _
      rw [hx]
      by_cases h : x ∈ s <;> simp [u, g, h, phase_mul]
    change ‖∫ x, ψ.val x * f x‖ₑ = ∫⁻ x in s, ‖f x‖ₑ
    rw [heq, integral_complex_ofReal, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (integral_nonneg fun x => norm_nonneg (f x))]
    exact ofReal_integral_norm_eq_lintegral_enorm
      (integrableOn_Lp_of_measure_ne_top f (by norm_num) hfin)

private lemma detect (φ : Signal d) {r : ℝ≥0∞} (hr : r < mass φ) :
    ∃ ψ : Test d, Continuous (pairing ψ) ∧ r < pairing ψ φ := by
  have hd : Directed (· ⊆ ·) (fun n : ℕ => ball (0 : Space d) (n : ℝ)) :=
    Monotone.directed_le fun _ _ h => ball_subset_ball (Nat.cast_le.mpr h)
  have he := setLIntegral_iUnion_of_directed (μ := volume) (fun x => ‖fourier φ x‖ₑ) hd
  rw [iUnion_ball_nat, Measure.restrict_univ] at he
  rw [mass, he] at hr
  obtain ⟨n, hn⟩ := lt_iSup_iff.mp hr
  have hp : 0 < (n : ℝ) := by
    cases n with
    | zero => simp at hn
    | succ n => positivity
  obtain ⟨ψ, hc, heq⟩ := ball_test φ _ measurableSet_ball
    (measure_ball_pos volume 0 hp).ne' measure_ball_lt_top.ne
  exact ⟨ψ, hc, hn.trans_eq heq.symm⟩

private lemma mass_lsc : LowerSemicontinuous (mass (d := d)) := by
  intro φ r hr
  obtain ⟨ψ, hc, hψ⟩ := detect φ hr
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hψ)] with y hy
  exact lt_of_lt_of_le hy (pairing_le ψ y)

private lemma test_bound (ψ : Test d) : ∀ᵐ x ∂volume, ‖ψ.val x‖ ≤ 1 := by
  have h : eLpNormEssSup ψ.val volume = 1 := by
    rw [← eLpNorm_exponent_top, ← Lp.enorm_def, ← ofReal_norm, ψ.property]
    simp
  filter_upwards [ae_le_eLpNormEssSup (f := ψ.val) (μ := volume)] with x hx
  have he := hx.trans_eq h
  rw [← ofReal_norm, ENNReal.ofReal_le_one] at he
  exact he

/- 对任意测试函数，截断后的配对是 L² 上的连续函数。 -/
private lemma continuous_cut (ψ : Test d) (s : Set (Space d)) (hs : MeasurableSet s)
    (hfin : volume s ≠ ∞) :
    Continuous (fun φ : Signal d => ∫ x in s, ψ.val x * fourier φ x) := by
  let g := s.indicator (fun x => conj (ψ.val x))
  have hm : Measurable g :=
    (Complex.continuous_conj.measurable.comp (Lp.stronglyMeasurable ψ.val).measurable).indicator hs
  have hg : MemLp g 2 volume := by
    apply (memLp_indicator_const 2 hs (1 : ℂ) (Or.inr hfin)).mono hm.aestronglyMeasurable
    filter_upwards [test_bound ψ] with x hx
    by_cases h : x ∈ s <;> simp [g, h, hx]
  have he : (fun φ : Signal d => ∫ x in s, ψ.val x * fourier φ x) =
      fun φ => ⟪hg.toLp g, fourier φ⟫_ℂ := by
    funext φ
    rw [← integral_indicator hs, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [RCLike.inner_apply, hx]
    by_cases h : x ∈ s <;> simp [g, h, mul_comm]
  rw [he]
  exact continuous_const.inner (Lp.fourierTransformₗᵢ (Space d) ℂ).continuous

private lemma well_defined {μ : Measure (Signal d)} (h : ∀ φ ∈ μ.support, mass φ < ∞)
    (ψ : Test d) :
    (∀ φ ∈ μ.support, Integrable (fun x => ψ.val x * fourier φ x)) ∧
    AEMeasurable (pairing ψ) μ := by
  have hi : ∀ φ ∈ μ.support, Integrable (fun x => ψ.val x * fourier φ x) := by
    intro φ hφ
    have hf : Integrable (fourier φ) :=
      ⟨(Lp.stronglyMeasurable _).aestronglyMeasurable, h φ hφ⟩
    exact hf.bdd_mul (Lp.stronglyMeasurable ψ.val).aestronglyMeasurable (test_bound ψ)
  refine ⟨hi, ?_⟩
  let s := fun n : ℕ => ball (0 : Space d) (n : ℝ)
  have hmono : Monotone s := fun _ _ hn => ball_subset_ball (Nat.cast_le.mpr hn)
  apply ENNReal.aemeasurable_of_tendsto (fun n =>
    (continuous_cut ψ (s n) measurableSet_ball measure_ball_lt_top.ne).enorm.measurable.aemeasurable)
  have ha : ∀ᵐ φ ∂μ, φ ∈ μ.support := Measure.support_mem_ae
  filter_upwards [ha] with φ hφ
  have hu : (⋃ n, s n) = univ := iUnion_ball_nat _
  have hd := tendsto_setIntegral_of_monotone (fun _ => measurableSet_ball) hmono
    ((hi φ hφ).integrableOn (s := ⋃ n, s n))
  rw [hu, Measure.restrict_univ] at hd
  exact hd.enorm

private lemma duality (φ : Signal d) : (⨆ ψ : Test d, pairing ψ φ) = mass φ := by
  refine le_antisymm (iSup_le fun ψ => pairing_le ψ φ) (le_of_not_gt fun h => ?_)
  obtain ⟨ψ, _, hψ⟩ := detect φ h
  exact (not_lt_of_ge (le_iSup (fun ψ => pairing ψ φ) ψ)) hψ

private lemma forward (μ : Measure (Signal d)) (k : ℕ) : A μ k ≤ B μ k := by
  exact iSup_le fun ψ => lintegral_mono fun φ => pow_le_pow_left' (pairing_le ψ φ) _

private def radius (μ : Measure (Signal d)) : ℝ≥0∞ :=
  ⨆ φ : μ.support, mass φ.val

variable {μ : Measure (Signal d)} [IsProbabilityMeasure μ]

private lemma upper (μ : Measure (Signal d)) [IsProbabilityMeasure μ] (k : ℕ) :
    B μ k ≤ radius μ ^ (2*k) := by
  refine (setLIntegral_le_lintegral _ _).trans ?_
  calc
    _ ≤ ∫⁻ _ : Signal d, radius μ ^ (2*k) ∂μ := by
      apply lintegral_mono_ae
      have ha : ∀ᵐ φ ∂μ, φ ∈ μ.support := Measure.support_mem_ae
      filter_upwards [ha] with φ hφ
      exact pow_le_pow_left' (le_iSup (fun y : μ.support => mass y.val) ⟨φ, hφ⟩) _
    _ = _ := by simp

/- 同一测试函数在整个邻域上给出下界，邻域概率与矩的阶数无关。 -/
private lemma lower (hs : ∀ᵐ φ ∂μ, ‖φ‖ = 1) {r : ℝ≥0} (hr : (r : ℝ≥0∞) < radius μ) :
    ∃ p : ℝ≥0, 0 < p ∧ ∀ k : ℕ, (r : ℝ≥0∞) ^ (2*k) * p ≤ A μ k := by
  obtain ⟨φ, hφ⟩ := lt_iSup_iff.mp hr
  obtain ⟨ψ, hc, hψ⟩ := detect φ.val hφ
  let U := {y | (r : ℝ≥0∞) < pairing ψ y}
  have ho : IsOpen U := isOpen_lt continuous_const hc
  have hp := (Measure.mem_support_iff_forall φ.val).mp φ.property U (ho.mem_nhds hψ)
  have hfin := measure_ne_top μ U
  refine ⟨(μ U).toNNReal, ENNReal.toNNReal_pos hp.ne' hfin, fun k => ?_⟩
  have he : μ.restrict {φ : Signal d | ‖φ‖ = 1} = μ :=
    Measure.restrict_eq_self_of_ae_mem hs
  unfold A
  simp only [he, ENNReal.coe_toNNReal hfin]
  refine le_iSup_of_le ψ ?_
  rw [← setLIntegral_const]
  exact (setLIntegral_mono' ho.measurableSet fun y hy =>
    pow_le_pow_left' (le_of_lt (show (r : ℝ≥0∞) < pairing ψ y from hy)) _).trans
      (setLIntegral_le_lintegral U _)

private lemma radius_bound (hs : ∀ᵐ φ ∂μ, ‖φ‖ = 1) {C ε : ℝ≥0} (he : 0 < ε)
    (hg : ∀ k : ℕ, 1 ≤ k → A μ k ≤ (C : ℝ≥0∞) * (ε : ℝ≥0∞) ^ (2*k)) :
    radius μ ≤ ε := by
  by_contra! h
  obtain ⟨r, hr, hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
  obtain ⟨p, hp, hl⟩ := lower hs hr'
  have hratio : 1 < r / ε := (one_lt_div he).mpr (ENNReal.coe_lt_coe.mp hr)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / p) hratio
  let k := n + 1
  have hlt : C / p < (r / ε) ^ (2*k) :=
    hn.trans_le (pow_le_pow_right₀ hratio.le (by dsimp [k]; omega))
  rw [div_pow, lt_div_iff₀ (pow_pos he _), div_mul_eq_mul_div, div_lt_iff₀ hp] at hlt
  have hb := (hl k).trans (hg k (by dsimp [k]; omega))
  rw [← ENNReal.coe_pow, ← ENNReal.coe_mul, ← ENNReal.coe_pow, ← ENNReal.coe_mul,
    ENNReal.coe_le_coe] at hb
  exact (not_lt_of_ge hb) hlt

private lemma reverse_bound (hs : ∀ᵐ φ ∂μ, ‖φ‖ = 1) (hfin : radius μ ≠ ∞)
    (q : ℝ≥0) (hq : 1 < q) :
    ∃ D : ℝ≥0, 0 < D ∧ ∀ k : ℕ, 1 ≤ k →
      B μ k ≤ (D : ℝ≥0∞) * (q : ℝ≥0∞) ^ (2*k) * A μ k := by
  by_cases hz : radius μ = 0
  · refine ⟨1, one_pos, fun k hk => (upper μ k).trans ?_⟩
    rw [hz, zero_pow (by omega : 2*k ≠ 0)]
    exact zero_le
  let r := (radius μ).toNNReal / q
  have hr : (r : ℝ≥0∞) < radius μ := by
    have H := ENNReal.coe_lt_coe.mpr (div_lt_self (ENNReal.toNNReal_pos hz hfin) hq)
    rwa [ENNReal.coe_toNNReal hfin] at H
  obtain ⟨p, hp, hl⟩ := lower hs hr
  have hq0 : 0 < q := one_pos.trans hq
  have he : (q : ℝ≥0∞) * r = radius μ := by
    rw [← ENNReal.coe_mul, show q * r = (radius μ).toNNReal from
      mul_div_cancel₀ _ hq0.ne', ENNReal.coe_toNNReal hfin]
  refine ⟨p⁻¹, inv_pos.mpr hp, fun k _ => (upper μ k).trans ?_⟩
  calc
    _ = (↑(p⁻¹) : ℝ≥0∞) * (q : ℝ≥0∞) ^ (2*k) * ((r : ℝ≥0∞) ^ (2*k) * p) := by
      rw [← he, mul_pow, ENNReal.coe_inv hp.ne']
      have hcancel := ENNReal.inv_mul_cancel (ENNReal.coe_pos.mpr hp).ne' ENNReal.coe_ne_top
      calc
        _ = ((p : ℝ≥0∞)⁻¹ * p) * ((q : ℝ≥0∞) ^ (2*k) * (r : ℝ≥0∞) ^ (2*k)) := by
          rw [hcancel, one_mul]
        _ = _ := by ac_rfl
    _ ≤ _ := mul_le_mul_right (hl k) _

end OMA.S_mo_469269_c2

theorem OMA.solution : type_of% @OMA.S_mo_469269_c2.main := by
  intro d _ μ hμ hs
  refine ⟨mass_lsc, duality, fun k _ => forward μ k, ?_⟩
  intro C ε _ he hg
  have h := radius_bound hs he hg
  have bound : ∀ φ ∈ μ.support, mass φ ≤ ε := fun φ hφ =>
    (le_iSup (fun y : μ.support => mass y.val) ⟨φ, hφ⟩).trans h
  refine ⟨bound, well_defined (μ := μ) (fun φ hφ => (bound φ hφ).trans_lt ENNReal.coe_lt_top),
    fun k _ => (upper μ k).trans (pow_le_pow_left' h _),
    reverse_bound hs (ne_top_of_le_ne_top ENNReal.coe_ne_top h)⟩

end
