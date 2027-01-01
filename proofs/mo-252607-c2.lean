import OMAStatements.S_mo_252607_c2

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Nat

namespace OMA_mo_252607_c2_aux

open OMA.S_mo_252607_c2

/-! ## Section 1: Orlicz `psi_1` seminorm on real random variables -/

lemma psi1Set_bddBelow {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → ℝ) :
    BddBelow (psi1Set μ Y) :=
  ⟨0, fun _ ht => ht.1.le⟩

lemma psi1Norm_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → ℝ) :
    0 ≤ psi1Norm μ Y :=
  Real.sInf_nonneg fun _ ht => ht.1.le

lemma psi1Set_mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Y : Ω → ℝ}
    (hYm : AEMeasurable Y μ) {t s : ℝ} (ht : t ∈ psi1Set μ Y) (hts : t ≤ s) :
    s ∈ psi1Set μ Y := by
  have hs : 0 < s := lt_of_lt_of_le ht.1 hts
  have hle : ∀ ω, Real.exp (|Y ω| / s) ≤ Real.exp (|Y ω| / t) := fun ω =>
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (abs_nonneg _) ht.1 hts)
  have hmeas : AEStronglyMeasurable (fun ω => Real.exp (|Y ω| / s)) μ :=
    ((hYm.abs.div_const s).exp).aestronglyMeasurable
  have hint : Integrable (fun ω => Real.exp (|Y ω| / s)) μ :=
    ht.2.1.mono' hmeas (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hle ω)
  exact ⟨hs, hint, (integral_mono hint ht.2.1 hle).trans ht.2.2⟩

lemma mem_psi1Set_of_ae_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : Y =ᵐ[μ] 0) {t : ℝ} (ht : 0 < t) :
    t ∈ psi1Set μ Y := by
  have hae : (fun ω => Real.exp (|Y ω| / t)) =ᵐ[μ] fun _ => (1 : ℝ) :=
    hY.mono fun ω hω => by simp [hω]
  refine ⟨ht, (integrable_const (1 : ℝ)).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  norm_num

lemma isSubExpRV_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] : IsSubExpRV μ (fun _ : Ω => (0 : ℝ)) :=
  ⟨aemeasurable_const, ⟨1, mem_psi1Set_of_ae_zero μ (EventuallyEq.refl _ _) one_pos⟩⟩

lemma psi1Norm_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] : psi1Norm μ (fun _ : Ω => (0 : ℝ)) = 0 := by
  apply le_antisymm _ (psi1Norm_nonneg μ _)
  exact le_of_forall_pos_le_add fun ε hε => by
    rw [zero_add]
    exact csInf_le (psi1Set_bddBelow μ _) (mem_psi1Set_of_ae_zero μ (EventuallyEq.refl _ _) hε)

lemma mem_psi1Set_psi1Norm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : IsSubExpRV μ Y)
    (hpos : 0 < psi1Norm μ Y) : psi1Norm μ Y ∈ psi1Set μ Y := by
  set t₀ := psi1Norm μ Y
  have hseq : ∀ n : ℕ, ∃ t ∈ psi1Set μ Y, t < t₀ + 1 / ((n : ℝ) + 1) := by
    intro n
    have hlt : t₀ < t₀ + 1 / ((n : ℝ) + 1) :=
      lt_add_of_pos_right t₀ (by positivity)
    obtain ⟨t, ht, htlt⟩ := exists_lt_of_csInf_lt hY.2 hlt
    exact ⟨t, ht, htlt⟩
  choose t ht_mem ht_lt using hseq
  have ht_ge : ∀ n, t₀ ≤ t n := fun n => csInf_le (psi1Set_bddBelow μ Y) (ht_mem n)
  have ht_tend : Tendsto t atTop (𝓝 t₀) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ ht_ge
      (fun n => (ht_lt n).le)
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.add h0
  let f : ℕ → Ω → ℝ≥0∞ := fun n ω => ENNReal.ofReal (Real.exp (|Y ω| / t n))
  let g : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (|Y ω| / t₀))
  have hf_meas : ∀ n, AEMeasurable (f n) μ := fun n =>
    ((hY.1.abs.div_const (t n)).exp).ennreal_ofReal
  have hg_meas : AEMeasurable g μ :=
    ((hY.1.abs.div_const t₀).exp).ennreal_ofReal
  have hlim : ∀ ω, liminf (fun n => f n ω) atTop = g ω := fun ω => by
    have hcont : Tendsto (fun n => f n ω) atTop (𝓝 (g ω)) := by
      refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
      refine (Real.continuous_exp.tendsto _).comp ?_
      exact tendsto_const_nhds.div ht_tend hpos.ne'
    exact hcont.liminf_eq
  have hf_int : ∀ n, ∫⁻ ω, f n ω ∂μ ≤ 2 := fun n => by
    have hmem := ht_mem n
    rw [← ofReal_integral_eq_lintegral_ofReal hmem.2.1
      (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    calc ENNReal.ofReal (∫ ω, Real.exp (|Y ω| / t n) ∂μ)
        ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal hmem.2.2
      _ = 2 := by norm_num
  have hg_lint : ∫⁻ ω, g ω ∂μ ≤ 2 := by
    calc ∫⁻ ω, g ω ∂μ
        = ∫⁻ ω, liminf (fun n => f n ω) atTop ∂μ := by simp_rw [hlim]
      _ ≤ liminf (fun n => ∫⁻ ω, f n ω ∂μ) atTop := lintegral_liminf_le' hf_meas
      _ ≤ liminf (fun _ : ℕ => (2 : ℝ≥0∞)) atTop := liminf_le_liminf (Eventually.of_forall hf_int)
      _ = 2 := by simp
  have hg_int : Integrable (fun ω => Real.exp (|Y ω| / t₀)) μ := by
    refine ⟨((hY.1.abs.div_const t₀).exp).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun ω => ‖Real.exp (|Y ω| / t₀)‖ₑ) = g := by
      ext ω
      simp [g, Real.enorm_eq_ofReal (Real.exp_pos _).le]
    rw [heq]
    exact lt_of_le_of_lt hg_lint (by norm_num)
  have hg_le : ∫ ω, Real.exp (|Y ω| / t₀) ∂μ ≤ 2 := by
    have hof : ENNReal.ofReal (∫ ω, Real.exp (|Y ω| / t₀) ∂μ) ≤ ENNReal.ofReal 2 := by
      rw [ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ fun _ => (Real.exp_pos _).le)]
      simpa [g] using hg_lint
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hof
  exact ⟨hpos, hg_int, hg_le⟩

lemma tail_bound_of_mem {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} {K : ℝ} (hK : K ∈ psi1Set μ Y)
    {t : ℝ} : μ.real {ω | t ≤ |Y ω|} ≤ 2 * Real.exp (-t / K) := by
  have hKpos : 0 < K := hK.1
  have heq : {ω | t ≤ |Y ω|} = {ω | Real.exp (t / K) ≤ Real.exp (|Y ω| / K)} := by
    ext ω
    simp only [mem_ofPred_eq, Real.exp_le_exp]
    exact div_le_div_iff_of_pos_right hKpos |>.symm
  rw [heq]
  have hmk : Real.exp (t / K) * μ.real {ω | Real.exp (t / K) ≤ Real.exp (|Y ω| / K)} ≤
      ∫ ω, Real.exp (|Y ω| / K) ∂μ :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => (Real.exp_pos _).le) hK.2.1 _
  have h1 : μ.real {ω | Real.exp (t / K) ≤ Real.exp (|Y ω| / K)} ≤
      2 / Real.exp (t / K) := by
    rw [le_div_iff₀' (Real.exp_pos _)]
    exact hmk.trans hK.2.2
  calc μ.real {ω | Real.exp (t / K) ≤ Real.exp (|Y ω| / K)}
      ≤ 2 / Real.exp (t / K) := h1
    _ = 2 * Real.exp (-t / K) := by rw [div_eq_mul_inv, ← Real.exp_neg, neg_div]

lemma psi1Norm_eq_zero_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : IsSubExpRV μ Y) :
    psi1Norm μ Y = 0 ↔ Y =ᵐ[μ] 0 := by
  constructor
  · intro hz
    have hnull_pos : ∀ m : ℕ, μ {ω | (1 : ℝ) / ((m : ℝ) + 1) ≤ |Y ω|} = 0 := by
      intro m
      set ε : ℝ := 1 / ((m : ℝ) + 1)
      have hε : 0 < ε := by positivity
      have hle_real : μ.real {ω | ε ≤ |Y ω|} = 0 := by
        apply le_antisymm _ measureReal_nonneg
        refine le_of_forall_pos_le_add fun δ hδ => ?_
        rw [zero_add]
        have hlim : Tendsto (fun n : ℕ => 2 * Real.exp (-ε * ((n : ℝ) + 1))) atTop (𝓝 0) := by
          have h1 : Tendsto (fun n : ℕ => -ε * ((n : ℝ) + 1)) atTop atBot := by
            refine Tendsto.const_mul_atTop_of_neg (by linarith) ?_
            exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
          simpa using (Real.tendsto_exp_atBot.comp h1).const_mul 2
        obtain ⟨n, hn⟩ := ((tendsto_order.mp hlim).2 δ hδ).exists
        have hlt : psi1Norm μ Y < 1 / ((n : ℝ) + 1) := by rw [hz]; positivity
        obtain ⟨s, hs_mem, hs_lt⟩ := exists_lt_of_csInf_lt hY.2 hlt
        have hmem_inv : (1 : ℝ) / ((n : ℝ) + 1) ∈ psi1Set μ Y := psi1Set_mono hY.1 hs_mem hs_lt.le
        have htb := tail_bound_of_mem hmem_inv (t := ε)
        have hdiv : -ε / (1 / ((n : ℝ) + 1)) = -ε * ((n : ℝ) + 1) := by
          field_simp
        rw [hdiv] at htb
        exact htb.trans hn.le
      exact (measureReal_eq_zero_iff (measure_ne_top μ _)).mp hle_real
    have hsub : {ω | Y ω ≠ 0} ⊆ ⋃ m : ℕ, {ω | (1 : ℝ) / ((m : ℝ) + 1) ≤ |Y ω|} := by
      intro ω hω
      simp only [mem_ofPred_eq, ne_eq] at hω
      have hpos : 0 < |Y ω| := abs_pos.mpr hω
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
      exact mem_iUnion.mpr ⟨m, hm.le⟩
    have hzero : μ {ω | Y ω ≠ 0} = 0 :=
      measure_mono_null hsub (measure_iUnion_null hnull_pos)
    exact ae_iff.mpr hzero
  · intro h0
    apply le_antisymm _ (psi1Norm_nonneg μ Y)
    exact le_of_forall_pos_le_add fun ε hε => by
      rw [zero_add]
      exact csInf_le (psi1Set_bddBelow μ Y) (mem_psi1Set_of_ae_zero μ h0 hε)

lemma mem_psi1Set_of_psi1Norm_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : IsSubExpRV μ Y)
    {K : ℝ} (hK : 0 < K) (hle : psi1Norm μ Y ≤ K) : K ∈ psi1Set μ Y := by
  rcases (psi1Norm_nonneg μ Y).eq_or_lt with hz | hpos
  · exact mem_psi1Set_of_ae_zero μ ((psi1Norm_eq_zero_iff hY).mp hz.symm) hK
  · exact psi1Set_mono hY.1 (mem_psi1Set_psi1Norm hY hpos) hle

lemma moment_bound_of_mem {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hYm : AEMeasurable Y μ)
    {K : ℝ} (hK : K ∈ psi1Set μ Y) (k : ℕ) :
    Integrable (fun ω => |Y ω| ^ k) μ ∧ ∫ ω, |Y ω| ^ k ∂μ ≤ 2 * (k ! : ℝ) * K ^ k := by
  have hKpos : 0 < K := hK.1
  have hfac_pos : (0 : ℝ) < (k ! : ℝ) := by positivity
  have hpt : ∀ ω, |Y ω| ^ k ≤ ((k ! : ℝ) * K ^ k) * Real.exp (|Y ω| / K) := by
    intro ω
    have h1 : (|Y ω| / K) ^ k / (k ! : ℝ) ≤ Real.exp (|Y ω| / K) :=
      Real.pow_div_factorial_le_exp (|Y ω| / K) (div_nonneg (abs_nonneg _) hKpos.le) k
    rw [div_pow, div_div, div_le_iff₀ (by positivity)] at h1
    linarith
  have hint_dom : Integrable (fun ω => ((k ! : ℝ) * K ^ k) * Real.exp (|Y ω| / K)) μ :=
    hK.2.1.const_mul _
  have hint : Integrable (fun ω => |Y ω| ^ k) μ :=
    hint_dom.mono' (hYm.abs.pow_const k).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) k)]
        exact hpt ω)
  refine ⟨hint, ?_⟩
  calc ∫ ω, |Y ω| ^ k ∂μ
      ≤ ∫ ω, ((k ! : ℝ) * K ^ k) * Real.exp (|Y ω| / K) ∂μ := integral_mono hint hint_dom hpt
    _ = ((k ! : ℝ) * K ^ k) * ∫ ω, Real.exp (|Y ω| / K) ∂μ := integral_const_mul _ _
    _ ≤ ((k ! : ℝ) * K ^ k) * 2 := by
        exact mul_le_mul_of_nonneg_left hK.2.2 (by positivity)
    _ = 2 * (k ! : ℝ) * K ^ k := by ring

lemma isSubExpRV_const_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : IsSubExpRV μ Y) (a : ℝ) :
    IsSubExpRV μ (fun ω => a * Y ω) ∧
      psi1Norm μ (fun ω => a * Y ω) = |a| * psi1Norm μ Y := by
  by_cases ha : a = 0
  · subst ha
    simpa [zero_mul] using And.intro (isSubExpRV_zero μ) (psi1Norm_zero μ)
  · have hapos : 0 < |a| := abs_pos.mpr ha
    have hset : psi1Set μ (fun ω => a * Y ω) = (fun t => |a| * t) '' psi1Set μ Y := by
      ext s
      constructor
      · intro hs
        refine ⟨s / |a|, ?_, mul_div_cancel₀ s hapos.ne'⟩
        have hpos' : 0 < s / |a| := div_pos hs.1 hapos
        have hfun : (fun ω => Real.exp (|Y ω| / (s / |a|))) =
            fun ω => Real.exp (|a * Y ω| / s) := by
          ext ω; congr 1; rw [abs_mul]; field_simp [hapos.ne', hs.1.ne']
        exact ⟨hpos', hfun.symm ▸ hs.2.1, by rw [hfun]; exact hs.2.2⟩
      · rintro ⟨t, ht, rfl⟩
        have hpos' : 0 < |a| * t := mul_pos hapos ht.1
        have hfun : (fun ω => Real.exp (|a * Y ω| / (|a| * t))) =
            fun ω => Real.exp (|Y ω| / t) := by
          ext ω; congr 1; rw [abs_mul]; field_simp [hapos.ne', ht.1.ne']
        exact ⟨hpos', hfun.symm ▸ ht.2.1, by rw [hfun]; exact ht.2.2⟩
    refine ⟨⟨hY.1.const_mul a, hset.symm ▸ hY.2.image _⟩, ?_⟩
    unfold psi1Norm
    rw [hset]
    apply le_antisymm
    · rw [← div_le_iff₀' hapos]
      refine le_csInf hY.2 fun t ht => ?_
      rw [div_le_iff₀' hapos]
      exact csInf_le (by exact ⟨0, fun _ ⟨u, hu, h⟩ => h ▸ mul_nonneg hapos.le hu.1.le⟩)
        ⟨t, ht, rfl⟩
    · refine le_csInf (hY.2.image _) ?_
      rintro _ ⟨t, ht, rfl⟩
      exact mul_le_mul_of_nonneg_left (csInf_le (psi1Set_bddBelow μ Y) ht) hapos.le

lemma isSubExpRV_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y Z : Ω → ℝ} (hY : IsSubExpRV μ Y) (hZ : IsSubExpRV μ Z) :
    IsSubExpRV μ (fun ω => Y ω + Z ω) ∧
      psi1Norm μ (fun ω => Y ω + Z ω) ≤ psi1Norm μ Y + psi1Norm μ Z := by
  have hmem_add : ∀ {t s : ℝ}, t ∈ psi1Set μ Y → s ∈ psi1Set μ Z →
      t + s ∈ psi1Set μ (fun ω => Y ω + Z ω) := by
    intro t s ht hs
    have hts : 0 < t + s := add_pos ht.1 hs.1
    set θ : ℝ := t / (t + s)
    have hθ0 : 0 ≤ θ := div_nonneg ht.1.le hts.le
    have h1θ : 1 - θ = s / (t + s) := by dsimp [θ]; field_simp [hts.ne']; ring
    have hθ1 : 0 ≤ 1 - θ := by rw [h1θ]; exact div_nonneg hs.1.le hts.le
    have hpt : ∀ ω, Real.exp (|Y ω + Z ω| / (t + s)) ≤
        θ * Real.exp (|Y ω| / t) + (1 - θ) * Real.exp (|Z ω| / s) := by
      intro ω
      have htri : |Y ω + Z ω| / (t + s) ≤ θ * (|Y ω| / t) + (1 - θ) * (|Z ω| / s) := by
        have hsum : θ * (|Y ω| / t) + (1 - θ) * (|Z ω| / s) = (|Y ω| + |Z ω|) / (t + s) := by
          rw [h1θ]; dsimp [θ]; field_simp [ht.1.ne', hs.1.ne', hts.ne']
        rw [hsum]
        exact div_le_div_of_nonneg_right (abs_add_le _ _) hts.le
      calc Real.exp (|Y ω + Z ω| / (t + s))
          ≤ Real.exp (θ * (|Y ω| / t) + (1 - θ) * (|Z ω| / s)) := Real.exp_le_exp.mpr htri
        _ ≤ θ * Real.exp (|Y ω| / t) + (1 - θ) * Real.exp (|Z ω| / s) :=
            convexOn_exp.2 (mem_univ _) (mem_univ _) hθ0 hθ1 (by ring)
    have hdom : Integrable (fun ω => θ * Real.exp (|Y ω| / t) +
        (1 - θ) * Real.exp (|Z ω| / s)) μ :=
      (ht.2.1.const_mul θ).add (hs.2.1.const_mul (1 - θ))
    have hint : Integrable (fun ω => Real.exp (|Y ω + Z ω| / (t + s))) μ :=
      hdom.mono' (((hY.1.add hZ.1).abs.div_const (t + s)).exp).aestronglyMeasurable
        (ae_of_all _ fun ω => by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hpt ω)
    refine ⟨hts, hint, ?_⟩
    calc ∫ ω, Real.exp (|Y ω + Z ω| / (t + s)) ∂μ
        ≤ ∫ ω, (θ * Real.exp (|Y ω| / t) + (1 - θ) * Real.exp (|Z ω| / s)) ∂μ :=
          integral_mono hint hdom hpt
      _ = θ * ∫ ω, Real.exp (|Y ω| / t) ∂μ + (1 - θ) * ∫ ω, Real.exp (|Z ω| / s) ∂μ := by
          rw [integral_add (ht.2.1.const_mul θ) (hs.2.1.const_mul (1 - θ)),
            integral_const_mul, integral_const_mul]
      _ ≤ θ * 2 + (1 - θ) * 2 := by
          exact add_le_add (mul_le_mul_of_nonneg_left ht.2.2 hθ0)
            (mul_le_mul_of_nonneg_left hs.2.2 hθ1)
      _ = 2 := by ring
  obtain ⟨t₀, ht₀⟩ := hY.2
  obtain ⟨s₀, hs₀⟩ := hZ.2
  refine ⟨⟨hY.1.add hZ.1, ⟨t₀ + s₀, hmem_add ht₀ hs₀⟩⟩, ?_⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨t, ht_mem, ht_lt⟩ := exists_lt_of_csInf_lt hY.2 (show psi1Norm μ Y < psi1Norm μ Y + ε / 2 by linarith)
  obtain ⟨s, hs_mem, hs_lt⟩ := exists_lt_of_csInf_lt hZ.2 (show psi1Norm μ Z < psi1Norm μ Z + ε / 2 by linarith)
  have hle : psi1Norm μ (fun ω => Y ω + Z ω) ≤ t + s :=
    csInf_le (psi1Set_bddBelow μ _) (hmem_add ht_mem hs_mem)
  linarith

lemma isSubExpRV_finset_sum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (s : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ s, IsSubExpRV μ (f i)) :
    IsSubExpRV μ (fun ω => ∑ i ∈ s, f i ω) ∧
      psi1Norm μ (fun ω => ∑ i ∈ s, f i ω) ≤ ∑ i ∈ s, psi1Norm μ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa [Finset.sum_empty] using And.intro (isSubExpRV_zero μ) (le_of_eq (psi1Norm_zero μ))
  | insert a s ha ih =>
    have hfa : IsSubExpRV μ (f a) := hf a (Finset.mem_insert_self a s)
    have hfs := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hadd := isSubExpRV_add hfa hfs.1
    refine ⟨?_, ?_⟩
    · simpa [Finset.sum_insert ha] using hadd.1
    · simpa [Finset.sum_insert ha] using hadd.2.trans (add_le_add le_rfl hfs.2)

lemma isSubExpRV_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y Z : Ω → ℝ} (hYm : AEMeasurable Y μ)
    (hZ : IsSubExpRV μ Z) (hle : ∀ ω, |Y ω| ≤ |Z ω|) :
    IsSubExpRV μ Y ∧ psi1Norm μ Y ≤ psi1Norm μ Z := by
  have hsub : psi1Set μ Z ⊆ psi1Set μ Y := fun t ht => by
    have hpt : ∀ ω, Real.exp (|Y ω| / t) ≤ Real.exp (|Z ω| / t) := fun ω =>
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (hle ω) ht.1.le)
    have hint : Integrable (fun ω => Real.exp (|Y ω| / t)) μ :=
      ht.2.1.mono' ((hYm.abs.div_const t).exp).aestronglyMeasurable
        (ae_of_all _ fun ω => by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hpt ω)
    exact ⟨ht.1, hint, (integral_mono hint ht.2.1 hpt).trans ht.2.2⟩
  refine ⟨⟨hYm, hZ.2.mono hsub⟩, ?_⟩
  exact csInf_le_csInf (psi1Set_bddBelow μ Y) hZ.2 hsub

lemma integrable_of_isSubExpRV {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : IsSubExpRV μ Y) : Integrable Y μ := by
  obtain ⟨K, hK⟩ := hY.2
  have hm := (moment_bound_of_mem hY.1 hK 1).1
  simp only [pow_one] at hm
  exact hm.mono' hY.1.aestronglyMeasurable (ae_of_all _ fun _ => le_rfl)

/-! ## Section 2: Vector Orlicz `psi_1` norm -/

lemma isSubExpVec_iff_coords {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} (X : Ω → EuclideanSpace ℝ (Fin d)) :
    IsSubExpVec μ X ↔ ∀ i : Fin d, IsSubExpRV μ (fun ω => X ω i) := by
  constructor
  · intro hX i
    let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
    have he : ‖e‖ = 1 := by simp [e]
    have h := hX.1 e he
    have heq : (fun ω => inner ℝ e (X ω)) = fun ω => X ω i := by
      ext ω; simp [e, EuclideanSpace.inner_single_left]
    rwa [heq] at h
  · intro hcoord
    have hXm : AEMeasurable X μ := by
      have hfun : X = fun ω => (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => X ω i) := rfl
      rw [hfun]
      exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable.comp_aemeasurable
        (aemeasurable_pi_lambda _ fun i => (hcoord i).1)
    have hbound : ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
        IsSubExpRV μ (fun ω => inner ℝ v (X ω)) ∧
        psi1Norm μ (fun ω => inner ℝ v (X ω)) ≤ ∑ i : Fin d, psi1Norm μ (fun ω => X ω i) := by
      intro v hv
      have habs : ∀ ω, |inner ℝ v (X ω)| ≤ abs (∑ i : Fin d, |X ω i|) := by
        intro ω
        have h1 : inner ℝ v (X ω) = ∑ i : Fin d, X ω i * v i := by
          simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        rw [h1, abs_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg (X ω i))]
        calc |∑ i : Fin d, X ω i * v i|
            ≤ ∑ i : Fin d, |X ω i * v i| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i : Fin d, |X ω i| * |v i| := by simp_rw [abs_mul]
          _ ≤ ∑ i : Fin d, |X ω i| * 1 := by
              refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              have hsq : v i ^ 2 ≤ ∑ j : Fin d, ‖v j‖ ^ 2 := by
                have := Finset.single_le_sum (f := fun j : Fin d => ‖v j‖ ^ 2)
                  (fun j _ => sq_nonneg _) (Finset.mem_univ i)
                simpa [Real.norm_eq_abs, sq_abs] using this
              have hns : ∑ j : Fin d, ‖v j‖ ^ 2 = 1 := by
                rw [← EuclideanSpace.norm_sq_eq, hv, one_pow]
              nlinarith [sq_abs (v i), abs_nonneg (v i)]
          _ = ∑ i : Fin d, |X ω i| := by simp
      have hsum_abs : IsSubExpRV μ (fun ω => ∑ i : Fin d, |X ω i|) ∧
          psi1Norm μ (fun ω => ∑ i : Fin d, |X ω i|) ≤ ∑ i : Fin d, psi1Norm μ (fun ω => X ω i) := by
        have hci : ∀ i ∈ (Finset.univ : Finset (Fin d)), IsSubExpRV μ (fun ω => |X ω i|) :=
          fun i _ => (isSubExpRV_of_abs_le (hcoord i).1.abs (hcoord i) (fun ω => by simp)).1
        have hs := isSubExpRV_finset_sum Finset.univ (fun i ω => |X ω i|) hci
        refine ⟨hs.1, hs.2.trans (Finset.sum_le_sum fun i _ => ?_)⟩
        exact (isSubExpRV_of_abs_le (hcoord i).1.abs (hcoord i) (fun ω => by simp)).2
      have hinm : AEMeasurable (fun ω => inner ℝ v (X ω)) μ :=
        (continuous_const.inner continuous_id).measurable.comp_aemeasurable hXm
      have hdom := isSubExpRV_of_abs_le hinm hsum_abs.1 habs
      exact ⟨hdom.1, hdom.2.trans hsum_abs.2⟩
    refine ⟨fun v hv => (hbound v hv).1,
      ⟨∑ i : Fin d, psi1Norm μ (fun ω => X ω i), ?_⟩⟩
    rintro _ ⟨v, hv, rfl⟩
    exact (hbound v hv).2

lemma vecPsi1Set_nonempty_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} (X : Ω → EuclideanSpace ℝ (Fin d)) :
    {r : ℝ | ∃ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 ∧
      r = psi1Norm μ (fun ω => inner ℝ v (X ω))}.Nonempty ↔ 0 < d := by
  constructor
  · rintro ⟨_, v, hv, _⟩
    by_contra hd
    have h0 : d = 0 := by omega
    subst h0
    have : v = 0 := Subsingleton.elim _ _
    simp [this] at hv
  · intro hd
    let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
    exact ⟨_, e, by simp [e], rfl⟩

lemma isSubExpVec_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (d : ℕ) :
    IsSubExpVec μ (fun _ : Ω => (0 : EuclideanSpace ℝ (Fin d))) :=
  (isSubExpVec_iff_coords _).mpr fun _ => isSubExpRV_zero μ

lemma vecPsi1Norm_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (d : ℕ) :
    vecPsi1Norm μ (fun _ : Ω => (0 : EuclideanSpace ℝ (Fin d))) = 0 := by
  unfold vecPsi1Norm
  by_cases hd : 0 < d
  · apply le_antisymm
    · refine csSup_le ((vecPsi1Set_nonempty_iff _).mpr hd) ?_
      rintro _ ⟨v, _, rfl⟩
      simp [psi1Norm_zero]
    · obtain ⟨r, hr⟩ := (vecPsi1Set_nonempty_iff (μ := μ)
        (fun _ : Ω => (0 : EuclideanSpace ℝ (Fin d)))).mpr hd
      rcases hr with ⟨v, hv, rfl⟩
      have hle : psi1Norm μ (fun _ : Ω => inner ℝ v (0 : EuclideanSpace ℝ (Fin d))) ≤
          sSup {r : ℝ | ∃ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 ∧
            r = psi1Norm μ (fun _ : Ω => inner ℝ v (0 : EuclideanSpace ℝ (Fin d)))} :=
        le_csSup (isSubExpVec_zero μ d).2 ⟨v, hv, rfl⟩
      simpa [psi1Norm_zero] using hle
  · have hempty : {r : ℝ | ∃ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 ∧
        r = psi1Norm μ (fun _ : Ω => inner ℝ v (0 : EuclideanSpace ℝ (Fin d)))} = ∅ := by
      ext r; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h; exact hd ((vecPsi1Set_nonempty_iff _).mp ⟨r, h⟩)
    rw [hempty, Real.sSup_empty]

lemma vecPsi1Norm_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsSubExpVec μ X) : 0 ≤ vecPsi1Norm μ X := by
  unfold vecPsi1Norm
  by_cases hd : 0 < d
  · obtain ⟨r, v, hv, rfl⟩ := (vecPsi1Set_nonempty_iff (μ := μ) X).mpr hd
    exact (psi1Norm_nonneg μ _).trans (le_csSup hX.2 ⟨v, hv, rfl⟩)
  · have hempty : {r : ℝ | ∃ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 ∧
        r = psi1Norm μ (fun ω => inner ℝ v (X ω))} = ∅ := by
      ext r; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h; exact hd ((vecPsi1Set_nonempty_iff _).mp ⟨r, h⟩)
    rw [hempty, Real.sSup_empty]

lemma vecPsi1Norm_eq_zero_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsSubExpVec μ X) : vecPsi1Norm μ X = 0 ↔ X =ᵐ[μ] 0 := by
  constructor
  · intro hz
    have hcoord : ∀ i : Fin d, (fun ω => X ω i) =ᵐ[μ] 0 := by
      intro i
      let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
      have he : ‖e‖ = 1 := by simp [e]
      have hle : psi1Norm μ (fun ω => inner ℝ e (X ω)) ≤ vecPsi1Norm μ X :=
        le_csSup hX.2 ⟨e, he, rfl⟩
      have heq : (fun ω => inner ℝ e (X ω)) = fun ω => X ω i := by
        ext ω; simp [e, EuclideanSpace.inner_single_left]
      rw [heq, hz] at hle
      have h0 : psi1Norm μ (fun ω => X ω i) = 0 :=
        le_antisymm hle (psi1Norm_nonneg μ _)
      exact (psi1Norm_eq_zero_iff ((isSubExpVec_iff_coords X).mp hX i)).mp h0
    have hall : ∀ᵐ ω ∂μ, ∀ i : Fin d, X ω i = 0 := ae_all_iff.mpr hcoord
    exact hall.mono fun ω hω => by ext i; exact hω i
  · intro h0
    apply le_antisymm _ (vecPsi1Norm_nonneg hX)
    by_cases hd : 0 < d
    · refine csSup_le ((vecPsi1Set_nonempty_iff _).mpr hd) ?_
      rintro _ ⟨v, hv, rfl⟩
      have hae : (fun ω => inner ℝ v (X ω)) =ᵐ[μ] 0 :=
        h0.mono fun ω hω => by simp [hω]
      exact le_of_eq ((psi1Norm_eq_zero_iff (hX.1 v hv)).mpr hae)
    · have hempty : {r : ℝ | ∃ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 ∧
          r = psi1Norm μ (fun ω => inner ℝ v (X ω))} = ∅ := by
        ext r; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro h; exact hd ((vecPsi1Set_nonempty_iff _).mp ⟨r, h⟩)
      rw [vecPsi1Norm, hempty, Real.sSup_empty]

lemma isSubExpVec_smul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsSubExpVec μ X) (a : ℝ) :
    IsSubExpVec μ (fun ω => a • X ω) ∧
      vecPsi1Norm μ (fun ω => a • X ω) = |a| * vecPsi1Norm μ X := by
  have hsub : IsSubExpVec μ (fun ω => a • X ω) :=
    (isSubExpVec_iff_coords _).mpr fun i =>
      (isSubExpRV_const_mul ((isSubExpVec_iff_coords X).mp hX i) a).1
  refine ⟨hsub, ?_⟩
  by_cases hd : 0 < d
  · apply le_antisymm
    · refine csSup_le ((vecPsi1Set_nonempty_iff _).mpr hd) ?_
      rintro _ ⟨v, hv, rfl⟩
      have heq : (fun ω => inner ℝ v (a • X ω)) = fun ω => a * inner ℝ v (X ω) := by
        ext ω; rw [inner_smul_right]
      rw [heq, (isSubExpRV_const_mul (hX.1 v hv) a).2]
      exact mul_le_mul_of_nonneg_left (le_csSup hX.2 ⟨v, hv, rfl⟩) (abs_nonneg a)
    · by_cases ha : a = 0
      · subst ha; simpa [abs_zero, zero_mul] using vecPsi1Norm_nonneg hsub
      · have hapos : 0 < |a| := abs_pos.mpr ha
        rw [← le_div_iff₀' hapos]
        refine csSup_le ((vecPsi1Set_nonempty_iff _).mpr hd) ?_
        rintro _ ⟨v, hv, rfl⟩
        rw [le_div_iff₀' hapos]
        have heq : (fun ω => inner ℝ v (a • X ω)) = fun ω => a * inner ℝ v (X ω) := by
          ext ω; rw [inner_smul_right]
        rw [← (isSubExpRV_const_mul (hX.1 v hv) a).2, ← heq]
        exact le_csSup hsub.2 ⟨v, hv, rfl⟩
  · have h1 : {r : ℝ | ∃ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 ∧
        r = psi1Norm μ (fun ω => inner ℝ v (a • X ω))} = ∅ := by
      ext r; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h; exact hd ((vecPsi1Set_nonempty_iff _).mp ⟨r, h⟩)
    have h2 : {r : ℝ | ∃ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 ∧
        r = psi1Norm μ (fun ω => inner ℝ v (X ω))} = ∅ := by
      ext r; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h; exact hd ((vecPsi1Set_nonempty_iff _).mp ⟨r, h⟩)
    simp [vecPsi1Norm, h1, h2]

lemma isSubExpVec_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {X Y : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsSubExpVec μ X) (hY : IsSubExpVec μ Y) :
    IsSubExpVec μ (fun ω => X ω + Y ω) ∧
      vecPsi1Norm μ (fun ω => X ω + Y ω) ≤ vecPsi1Norm μ X + vecPsi1Norm μ Y := by
  have hsub : IsSubExpVec μ (fun ω => X ω + Y ω) :=
    (isSubExpVec_iff_coords _).mpr fun i =>
      (isSubExpRV_add ((isSubExpVec_iff_coords X).mp hX i)
        ((isSubExpVec_iff_coords Y).mp hY i)).1
  refine ⟨hsub, ?_⟩
  by_cases hd : 0 < d
  · refine csSup_le ((vecPsi1Set_nonempty_iff _).mpr hd) ?_
    rintro _ ⟨v, hv, rfl⟩
    have heq : (fun ω => inner ℝ v (X ω + Y ω)) = fun ω => inner ℝ v (X ω) + inner ℝ v (Y ω) := by
      ext ω; rw [inner_add_right]
    rw [heq]
    calc psi1Norm μ (fun ω => inner ℝ v (X ω) + inner ℝ v (Y ω))
        ≤ psi1Norm μ (fun ω => inner ℝ v (X ω)) + psi1Norm μ (fun ω => inner ℝ v (Y ω)) :=
          (isSubExpRV_add (hX.1 v hv) (hY.1 v hv)).2
      _ ≤ vecPsi1Norm μ X + vecPsi1Norm μ Y :=
          add_le_add (le_csSup hX.2 ⟨v, hv, rfl⟩) (le_csSup hY.2 ⟨v, hv, rfl⟩)
  · have h1 : {r : ℝ | ∃ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 ∧
        r = psi1Norm μ (fun ω => inner ℝ v (X ω + Y ω))} = ∅ := by
      ext r; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h; exact hd ((vecPsi1Set_nonempty_iff _).mp ⟨r, h⟩)
    simp only [vecPsi1Norm, h1, Real.sSup_empty]
    exact add_nonneg (vecPsi1Norm_nonneg hX) (vecPsi1Norm_nonneg hY)

/-! ## Section 3: Univariate MGF bound and Bernstein inequality -/

lemma hasSum_exp_real (x : ℝ) : HasSum (fun k : ℕ => x ^ k / (k ! : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

lemma mgf_le_exp_four_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} {K lam : ℝ}
    (hK : 0 < K) (hY : IsSubExpRV μ Y) (hmean : ∫ ω, Y ω ∂μ = 0)
    (hnorm : psi1Norm μ Y ≤ K) (hlam : |lam| ≤ 1 / (2 * K)) :
    Integrable (fun ω => Real.exp (lam * Y ω)) μ ∧
      ∫ ω, Real.exp (lam * Y ω) ∂μ ≤ Real.exp (4 * lam ^ 2 * K ^ 2) := by
  have hmemK : K ∈ psi1Set μ Y := mem_psi1Set_of_psi1Norm_le hY hK hnorm
  have hlamK : |lam| * K ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_right hlam hK.le
    field_simp [hK.ne'] at this
    linarith
  have hle_expK : ∀ ω, Real.exp (lam * Y ω) ≤ Real.exp (|Y ω| / K) := fun ω => by
    apply Real.exp_le_exp.mpr
    calc lam * Y ω ≤ |lam * Y ω| := le_abs_self _
      _ = |lam| * |Y ω| := abs_mul _ _
      _ ≤ (1 / (2 * K)) * |Y ω| := mul_le_mul_of_nonneg_right hlam (abs_nonneg _)
      _ ≤ (1 / K) * |Y ω| := by
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          exact one_div_le_one_div_of_le hK (by linarith)
      _ = |Y ω| / K := by ring
  have hint_exp : Integrable (fun ω => Real.exp (lam * Y ω)) μ :=
    hmemK.2.1.mono' ((hY.1.const_mul lam).exp).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hle_expK ω)
  refine ⟨hint_exp, ?_⟩
  let F : ℕ → Ω → ℝ := fun k ω => (lam * Y ω) ^ k / (k ! : ℝ)
  have hF_meas : ∀ k, AEStronglyMeasurable (F k) μ := fun k =>
    (((hY.1.const_mul lam).pow_const k).div_const _).aestronglyMeasurable
  have hF_norm_le : ∀ k ω, ‖F k ω‖ = |lam| ^ k * |Y ω| ^ k / (k ! : ℝ) := fun k ω => by
    simp only [F, norm_div, norm_pow, Real.norm_eq_abs, abs_mul,
      abs_of_pos (show (0 : ℝ) < (k ! : ℝ) by positivity)]
    rw [mul_pow]
  have hF_int_norm : ∀ k, ∫ ω, ‖F k ω‖ ∂μ ≤ 2 * (|lam| * K) ^ k := fun k => by
    have hm := moment_bound_of_mem hY.1 hmemK k
    have heq : (fun ω => ‖F k ω‖) = fun ω => (|lam| ^ k / (k ! : ℝ)) * |Y ω| ^ k := by
      ext ω; rw [hF_norm_le]; ring
    rw [heq, integral_const_mul]
    calc (|lam| ^ k / (k ! : ℝ)) * ∫ ω, |Y ω| ^ k ∂μ
        ≤ (|lam| ^ k / (k ! : ℝ)) * (2 * (k ! : ℝ) * K ^ k) :=
          mul_le_mul_of_nonneg_left hm.2 (by positivity)
      _ = 2 * (|lam| * K) ^ k := by
          rw [mul_pow]; field_simp [(show (k ! : ℝ) ≠ 0 by positivity)]
  have hF_int : ∀ k, Integrable (F k) μ := fun k => by
    have hm := (moment_bound_of_mem hY.1 hmemK k).1
    have hdom : Integrable (fun ω => (|lam| ^ k / (k ! : ℝ)) * |Y ω| ^ k) μ := hm.const_mul _
    exact hdom.mono' (hF_meas k) (ae_of_all _ fun ω => le_of_eq (by rw [hF_norm_le]; ring))
  have hsumm_geom : Summable (fun k : ℕ => 2 * (|lam| * K) ^ k) :=
    (summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left 2
  have hsumm_int : Summable (fun k : ℕ => ∫ ω, ‖F k ω‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hF_int_norm hsumm_geom
  have htsum_eq : ∫ ω, Real.exp (lam * Y ω) ∂μ = ∑' k : ℕ, ∫ ω, F k ω ∂μ := by
    have h1 := integral_tsum_of_summable_integral_norm hF_int hsumm_int
    have h2 : (fun ω => ∑' k : ℕ, F k ω) = fun ω => Real.exp (lam * Y ω) := by
      ext ω; exact (hasSum_exp_real (lam * Y ω)).tsum_eq
    rw [h2] at h1
    exact h1.symm
  have hsumm_F_int : Summable (fun k : ℕ => ∫ ω, F k ω ∂μ) :=
    Summable.of_norm_bounded hsumm_int fun k => norm_integral_le_integral_norm (F k)
  rw [htsum_eq]
  have hsplit : ∑' k : ℕ, ∫ ω, F k ω ∂μ =
      (∫ ω, F 0 ω ∂μ) + (∫ ω, F 1 ω ∂μ) + ∑' k : ℕ, ∫ ω, F (k + 2) ω ∂μ := by
    have h1 := hsumm_F_int.tsum_eq_zero_add
    have h2 := (hsumm_F_int.comp_injective Nat.succ_injective).tsum_eq_zero_add
    simp only [Function.comp_apply, Nat.succ_eq_add_one] at h2
    rw [h1, h2]
    ring
  rw [hsplit]
  have h0 : ∫ ω, F 0 ω ∂μ = 1 := by simp [F, probReal_univ]
  have h1 : ∫ ω, F 1 ω ∂μ = 0 := by simp [F, integral_const_mul, hmean]
  have htail : ∑' k : ℕ, ∫ ω, F (k + 2) ω ∂μ ≤ 4 * lam ^ 2 * K ^ 2 := by
    have hsumm_tail_int : Summable (fun k : ℕ => ∫ ω, F (k + 2) ω ∂μ) :=
      hsumm_F_int.comp_injective (add_left_injective 2)
    have hsumm_tail_geom : Summable (fun k : ℕ => 2 * (|lam| * K) ^ (k + 2)) :=
      hsumm_geom.comp_injective (add_left_injective 2)
    calc ∑' k : ℕ, ∫ ω, F (k + 2) ω ∂μ
        ≤ ∑' k : ℕ, 2 * (|lam| * K) ^ (k + 2) :=
          Summable.tsum_le_tsum (fun k => (le_abs_self _).trans
            ((abs_integral_le_integral_abs).trans (hF_int_norm (k + 2))))
            hsumm_tail_int hsumm_tail_geom
      _ = (2 * (|lam| * K) ^ 2) * ∑' k : ℕ, (|lam| * K) ^ k := by
          rw [← tsum_mul_left]
          congr 1; ext k; rw [pow_add]; ring
      _ = (2 * (|lam| * K) ^ 2) * (1 - |lam| * K)⁻¹ := by
          rw [tsum_geometric_of_lt_one (by positivity) (by linarith)]
      _ ≤ (2 * (|lam| * K) ^ 2) * 2 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [inv_le_comm₀ (by linarith) (by norm_num)]
          linarith
      _ = 4 * lam ^ 2 * K ^ 2 := by
          rw [mul_pow, sq_abs]; ring
  rw [h0, h1, add_zero]
  calc 1 + ∑' k : ℕ, ∫ ω, F (k + 2) ω ∂μ
      ≤ 1 + 4 * lam ^ 2 * K ^ 2 := by linarith
    _ ≤ Real.exp (4 * lam ^ 2 * K ^ 2) := by linarith [Real.add_one_le_exp (4 * lam ^ 2 * K ^ 2)]

lemma integrable_exp_mul_sum₀ {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} {t : ℝ}
    (h_indep : iIndepFun X μ) (h_meas : ∀ i, AEMeasurable (X i) μ)
    {s : Finset ι} (h_int : ∀ i ∈ s, Integrable (fun ω => Real.exp (t * X i ω)) μ) :
    Integrable (fun ω => Real.exp (t * (∑ i ∈ s, X i) ω)) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Pi.zero_apply, mul_zero, Real.exp_zero]
    exact integrable_const _
  | insert i s hi ih =>
    have hrec := ih fun j hj => h_int j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi]
    refine IndepFun.integrable_exp_mul_add ?_ (h_int i (Finset.mem_insert_self i s)) hrec
    exact (h_indep.indepFun_finsetSum_of_notMem₀ h_meas hi).symm

lemma univariate_bernstein_upper {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (n : ℕ) (Y : Fin n → Ω → ℝ) (K : ℝ)
    (hK : 0 < K) (hind : iIndepFun Y μ)
    (hY : ∀ i : Fin n, IsSubExpRV μ (Y i) ∧ ∫ ω, Y i ω ∂μ = 0 ∧ psi1Norm μ (Y i) ≤ K)
    (t : ℝ) (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ∑ i : Fin n, Y i ω} ≤
      Real.exp (-min (t ^ 2 / (16 * (n : ℝ) * K ^ 2)) (t / (4 * K))) := by
  by_cases hn : n = 0
  · subst hn
    have hmin : min (t ^ 2 / (16 * (0 : ℝ) * K ^ 2)) (t / (4 * K)) = 0 := by
      have : t ^ 2 / (16 * (0 : ℝ) * K ^ 2) = 0 := by simp
      rw [this]
      exact min_eq_left (by positivity)
    rw [Nat.cast_zero, hmin, neg_zero, Real.exp_zero]
    exact (measureReal_mono (subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    set lam : ℝ := min (t / (8 * (n : ℝ) * K ^ 2)) (1 / (2 * K))
    have hlam_nn : 0 ≤ lam := le_min (by positivity) (by positivity)
    have hlam_le : lam ≤ 1 / (2 * K) := min_le_right _ _
    have hmgf_i : ∀ i : Fin n, Integrable (fun ω => Real.exp (lam * Y i ω)) μ ∧
        mgf (Y i) μ lam ≤ Real.exp (4 * lam ^ 2 * K ^ 2) := fun i =>
      mgf_le_exp_four_sq hK (hY i).1 (hY i).2.1 (hY i).2.2
        (by rwa [abs_of_nonneg hlam_nn])
    have hint_sum : Integrable (fun ω => Real.exp (lam * (∑ i : Fin n, Y i) ω)) μ :=
      integrable_exp_mul_sum₀ hind (fun i => (hY i).1.1) (fun i _ => (hmgf_i i).1)
    have hch := measure_ge_le_exp_mul_mgf (μ := μ) (X := ∑ i : Fin n, Y i) t hlam_nn hint_sum
    have hsum_apply : {ω | t ≤ ∑ i : Fin n, Y i ω} = {ω | t ≤ (∑ i : Fin n, Y i) ω} := by
      ext ω; simp [Finset.sum_apply]
    rw [hsum_apply]
    calc μ.real {ω | t ≤ (∑ i : Fin n, Y i) ω}
        ≤ Real.exp (-lam * t) * mgf (∑ i : Fin n, Y i) μ lam := hch
      _ = Real.exp (-lam * t) * ∏ i : Fin n, mgf (Y i) μ lam := by
          rw [hind.mgf_sum₀ (fun i => (hY i).1.1) Finset.univ]
      _ ≤ Real.exp (-lam * t) * ∏ _i : Fin n, Real.exp (4 * lam ^ 2 * K ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          refine Finset.prod_le_prod (fun i _ => integral_nonneg fun _ => (Real.exp_pos _).le)
            (fun i _ => (hmgf_i i).2)
      _ = Real.exp (-lam * t + 4 * (n : ℝ) * lam ^ 2 * K ^ 2) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← Real.exp_nat_mul, ← Real.exp_add]
          congr 1; ring
      _ ≤ Real.exp (-min (t ^ 2 / (16 * (n : ℝ) * K ^ 2)) (t / (4 * K))) := by
          apply Real.exp_le_exp.mpr
          by_cases hcase : t / (8 * (n : ℝ) * K ^ 2) ≤ 1 / (2 * K)
          · have hlam_eq : lam = t / (8 * (n : ℝ) * K ^ 2) := min_eq_left hcase
            have hmin_eq : min (t ^ 2 / (16 * (n : ℝ) * K ^ 2)) (t / (4 * K)) =
                t ^ 2 / (16 * (n : ℝ) * K ^ 2) := by
              apply min_eq_left
              have ht_le : t ≤ 4 * (n : ℝ) * K := by
                have := mul_le_mul_of_nonneg_right hcase (show (0 : ℝ) ≤ 8 * (n : ℝ) * K ^ 2 by positivity)
                field_simp [hn_pos.ne', hK.ne'] at this
                linarith
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith [mul_le_mul_of_nonneg_left ht_le (show (0 : ℝ) ≤ 4 * t * K by positivity)]
            rw [hlam_eq, hmin_eq]
            field_simp [hn_pos.ne', hK.ne']
            ring_nf
            exact le_rfl
          · push Not at hcase
            have hlam_eq : lam = 1 / (2 * K) := min_eq_right hcase.le
            have ht_ge : 4 * (n : ℝ) * K ≤ t := by
              have := mul_le_mul_of_nonneg_right hcase.le (show (0 : ℝ) ≤ 8 * (n : ℝ) * K ^ 2 by positivity)
              field_simp [hn_pos.ne', hK.ne'] at this
              linarith
            have hmin_eq : min (t ^ 2 / (16 * (n : ℝ) * K ^ 2)) (t / (4 * K)) = t / (4 * K) := by
              apply min_eq_right
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith [mul_le_mul_of_nonneg_left ht_ge (show (0 : ℝ) ≤ 4 * t * K by positivity)]
            rw [hlam_eq, hmin_eq]
            field_simp [hK.ne']
            nlinarith

lemma univariate_bernstein {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (n : ℕ) (Y : Fin n → Ω → ℝ) (K : ℝ)
    (hK : 0 < K) (hind : iIndepFun Y μ)
    (hY : ∀ i : Fin n, IsSubExpRV μ (Y i) ∧ ∫ ω, Y i ω ∂μ = 0 ∧ psi1Norm μ (Y i) ≤ K)
    (t : ℝ) (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |∑ i : Fin n, Y i ω|} ≤
      2 * Real.exp (-min (t ^ 2 / (16 * (n : ℝ) * K ^ 2)) (t / (4 * K))) := by
  have hup := univariate_bernstein_upper n Y K hK hind hY t ht
  have hind_neg : iIndepFun (fun i ω => -Y i ω) μ :=
    hind.comp (fun _ => Neg.neg) (fun _ => measurable_neg)
  have hY_neg : ∀ i : Fin n, IsSubExpRV μ (fun ω => -Y i ω) ∧
      ∫ ω, -Y i ω ∂μ = 0 ∧ psi1Norm μ (fun ω => -Y i ω) ≤ K := fun i => by
    have hm := isSubExpRV_const_mul (hY i).1 (-1)
    simp only [neg_one_mul, abs_neg, abs_one, one_mul] at hm
    exact ⟨hm.1, by rw [integral_neg, (hY i).2.1, neg_zero], hm.2.le.trans (hY i).2.2⟩
  have hlo := univariate_bernstein_upper n (fun i ω => -Y i ω) K hK hind_neg hY_neg t ht
  have hsub : {ω | t ≤ |∑ i : Fin n, Y i ω|} ⊆
      {ω | t ≤ ∑ i : Fin n, Y i ω} ∪ {ω | t ≤ ∑ i : Fin n, -Y i ω} := by
    intro ω hω
    simp only [mem_ofPred_eq, mem_union, Finset.sum_neg_distrib] at hω ⊢
    rcases le_abs.mp hω with h | h
    · exact Or.inl h
    · exact Or.inr h
  calc μ.real {ω | t ≤ |∑ i : Fin n, Y i ω|}
      ≤ μ.real ({ω | t ≤ ∑ i : Fin n, Y i ω} ∪ {ω | t ≤ ∑ i : Fin n, -Y i ω}) :=
        measureReal_mono hsub
    _ ≤ μ.real {ω | t ≤ ∑ i : Fin n, Y i ω} + μ.real {ω | t ≤ ∑ i : Fin n, -Y i ω} :=
        measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-min (t ^ 2 / (16 * (n : ℝ) * K ^ 2)) (t / (4 * K))) := by linarith

/-! ## Section 4: Directional Bernstein and `1/2`-net Euclidean Bernstein -/

lemma directional_bernstein {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (d n : ℕ) (X : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (K : ℝ)
    (hK : 0 < K) (hind : iIndepFun X μ)
    (hX : ∀ i : Fin n, IsSubExpVec μ (X i) ∧
      (∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 → ∫ ω, inner ℝ v (X i ω) ∂μ = 0) ∧
      vecPsi1Norm μ (X i) ≤ K)
    (v : EuclideanSpace ℝ (Fin d)) (hv : ‖v‖ = 1) (t : ℝ) (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |inner ℝ v (∑ i : Fin n, X i ω)|} ≤
      2 * Real.exp (-min (t ^ 2 / (16 * (n : ℝ) * K ^ 2)) (t / (4 * K))) := by
  have hind_v : iIndepFun (fun i ω => inner ℝ v (X i ω)) μ :=
    hind.comp (fun _ x => inner ℝ v x) (fun _ => (continuous_const.inner continuous_id).measurable)
  have hY : ∀ i : Fin n, IsSubExpRV μ (fun ω => inner ℝ v (X i ω)) ∧
      ∫ ω, inner ℝ v (X i ω) ∂μ = 0 ∧ psi1Norm μ (fun ω => inner ℝ v (X i ω)) ≤ K := fun i =>
    ⟨(hX i).1.1 v hv, (hX i).2.1 v hv,
      (le_csSup (hX i).1.2 ⟨v, hv, rfl⟩).trans (hX i).2.2⟩
  have heq : {ω | t ≤ |inner ℝ v (∑ i : Fin n, X i ω)|} =
      {ω | t ≤ |∑ i : Fin n, inner ℝ v (X i ω)|} := by
    ext ω; simp [inner_sum]
  rw [heq]
  exact univariate_bernstein n (fun i ω => inner ℝ v (X i ω)) K hK hind_v hY t ht

lemma sep_card_le_five_pow (d : ℕ) (S : Finset (EuclideanSpace ℝ (Fin d)))
    (hsub : ∀ v ∈ S, ‖v‖ ≤ 1)
    (hsep : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → (1 : ℝ) / 2 < ‖u - v‖) :
    S.card ≤ 5 ^ d := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure E := volume
  have hdisj : Set.PairwiseDisjoint (S : Set E) (fun v => Metric.ball v (1 / 4 : ℝ)) := by
    intro u hu v hv huv
    rw [Function.onFun, Set.disjoint_left]
    intro x hxu hxv
    have h1 : ‖x - u‖ < 1 / 4 := by rwa [Metric.mem_ball, dist_eq_norm] at hxu
    have h2 : ‖x - v‖ < 1 / 4 := by rwa [Metric.mem_ball, dist_eq_norm] at hxv
    have h3 : ‖u - v‖ ≤ ‖x - u‖ + ‖x - v‖ := by
      have : u - v = (x - v) - (x - u) := by abel
      rw [this]
      calc ‖(x - v) - (x - u)‖ ≤ ‖x - v‖ + ‖x - u‖ := norm_sub_le _ _
        _ = ‖x - u‖ + ‖x - v‖ := add_comm _ _
    linarith [hsep u hu v hv huv]
  have hincl : (⋃ v ∈ S, Metric.ball v (1 / 4 : ℝ)) ⊆ Metric.ball (0 : E) (5 / 4 : ℝ) := by
    intro x hx
    simp only [mem_iUnion, Metric.mem_ball, dist_zero_right] at hx ⊢
    obtain ⟨v, hv, hxv⟩ := hx
    rw [dist_eq_norm] at hxv
    calc ‖x‖ = ‖(x - v) + v‖ := by congr 1; abel
      _ ≤ ‖x - v‖ + ‖v‖ := norm_add_le _ _
      _ < 1 / 4 + 1 := by linarith [hsub v hv]
      _ = 5 / 4 := by norm_num
  have hvol_eq : ∀ v : E, μ (Metric.ball v (1 / 4 : ℝ)) = μ (Metric.ball (0 : E) (1 / 4 : ℝ)) :=
    fun v => Measure.addHaar_ball_center μ v (1 / 4)
  have hsum_le : (S.card : ℝ≥0∞) * μ (Metric.ball (0 : E) (1 / 4 : ℝ)) ≤
      (5 ^ d : ℝ≥0∞) * μ (Metric.ball (0 : E) (1 / 4 : ℝ)) := by
    calc (S.card : ℝ≥0∞) * μ (Metric.ball (0 : E) (1 / 4 : ℝ))
        = ∑ v ∈ S, μ (Metric.ball v (1 / 4 : ℝ)) := by
          simp_rw [hvol_eq, Finset.sum_const, nsmul_eq_mul]
      _ = μ (⋃ v ∈ S, Metric.ball v (1 / 4 : ℝ)) :=
          (measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)).symm
      _ ≤ μ (Metric.ball (0 : E) (5 / 4 : ℝ)) := measure_mono hincl
      _ = ENNReal.ofReal ((5 : ℝ) ^ Module.finrank ℝ E) * μ (Metric.ball (0 : E) (1 / 4 : ℝ)) := by
          have := Measure.addHaar_ball_mul_of_pos μ (0 : E) (show (0 : ℝ) < 5 by norm_num) (1 / 4)
          have h54 : (5 : ℝ) * (1 / 4) = 5 / 4 := by norm_num
          rwa [h54] at this
      _ = (5 ^ d : ℝ≥0∞) * μ (Metric.ball (0 : E) (1 / 4 : ℝ)) := by
          rw [finrank_euclideanSpace, Fintype.card_fin]
          congr 1
          norm_cast
  have hb_pos : μ (Metric.ball (0 : E) (1 / 4 : ℝ)) ≠ 0 :=
    (Metric.measure_ball_pos μ (0 : E) (by norm_num)).ne'
  have hb_top : μ (Metric.ball (0 : E) (1 / 4 : ℝ)) ≠ ∞ :=
    measure_ball_lt_top.ne
  have hcard : (S.card : ℝ≥0∞) ≤ (5 ^ d : ℝ≥0∞) := by
    set b : ℝ≥0∞ := μ (Metric.ball (0 : E) (1 / 4 : ℝ))
    calc (S.card : ℝ≥0∞)
        = (S.card : ℝ≥0∞) * (b * b⁻¹) := by rw [ENNReal.mul_inv_cancel hb_pos hb_top, mul_one]
      _ = ((S.card : ℝ≥0∞) * b) * b⁻¹ := by rw [mul_assoc]
      _ ≤ ((5 ^ d : ℝ≥0∞) * b) * b⁻¹ := mul_le_mul_of_nonneg_right hsum_le zero_le
      _ = (5 ^ d : ℝ≥0∞) * (b * b⁻¹) := by rw [mul_assoc]
      _ = (5 ^ d : ℝ≥0∞) := by rw [ENNReal.mul_inv_cancel hb_pos hb_top, mul_one]
  exact_mod_cast hcard

lemma exists_half_net (d : ℕ) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin d)),
      N.card ≤ 5 ^ d ∧
      (∀ v ∈ N, ‖v‖ ≤ 1) ∧
      ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 → ∃ v ∈ N, ‖u - v‖ ≤ 1 / 2 := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let P : ℕ → Prop := fun k =>
    ∃ S : Finset E, S.card = k ∧ (∀ v ∈ S, ‖v‖ ≤ 1) ∧
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → (1 : ℝ) / 2 < ‖u - v‖)
  have hP0 : P 0 := ⟨∅, rfl, fun _ h => absurd h (Finset.notMem_empty _),
    fun _ h => absurd h (Finset.notMem_empty _)⟩
  have hPbdd : ∀ k, P k → k ≤ 5 ^ d := by
    rintro k ⟨S, rfl, hsub, hsep⟩
    exact sep_card_le_five_pow d S hsub hsep
  let m : ℕ := Nat.findGreatest P (5 ^ d)
  have hPm : P m := Nat.findGreatest_spec (Nat.zero_le (5 ^ d)) hP0
  obtain ⟨N, hNcard, hNsub, hNsep⟩ := hPm
  refine ⟨N, hNcard.symm ▸ Nat.findGreatest_le (5 ^ d), hNsub, ?_⟩
  intro u hu
  by_contra hno
  push Not at hno
  have hu_notin : u ∉ N := fun hmem => by
    have := hno u hmem
    simp at this
    linarith
  have hPsucc : P (m + 1) := by
    refine ⟨insert u N, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hu_notin, hNcard]
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hvN
      · exact hu.le
      · exact hNsub v hvN
    · intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hxN
      · rcases Finset.mem_insert.mp hy with rfl | hyN
        · exact absurd rfl hxy
        · exact hno y hyN
      · rcases Finset.mem_insert.mp hy with rfl | hyN
        · rw [norm_sub_rev]; exact hno x hxN
        · exact hNsep x hxN y hyN hxy
  have hle : m + 1 ≤ m := Nat.le_findGreatest (hPbdd (m + 1) hPsucc) hPsucc
  omega

lemma euclidean_bernstein {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (d n : ℕ) (X : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (K : ℝ)
    (hK : 0 < K) (hind : iIndepFun X μ)
    (hX : ∀ i : Fin n, IsSubExpVec μ (X i) ∧
      (∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 → ∫ ω, inner ℝ v (X i ω) ∂μ = 0) ∧
      vecPsi1Norm μ (X i) ≤ K)
    (t : ℝ) (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ‖∑ i : Fin n, X i ω‖} ≤
      2 * (5 : ℝ) ^ d * Real.exp (-min (t ^ 2 / (64 * (n : ℝ) * K ^ 2)) (t / (8 * K))) := by
  by_cases ht0 : t = 0
  · subst ht0
    have hpow : (1 : ℝ) ≤ (5 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, min_self, neg_zero, Real.exp_zero, mul_one]
    exact ((measureReal_mono (subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ).trans
      (by linarith)
  · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    obtain ⟨N, hNcard, hNnorm, hNcov⟩ := exists_half_net d
    have hsub : {ω | t ≤ ‖∑ i : Fin n, X i ω‖} ⊆
        ⋃ v ∈ N, {ω | t / 2 ≤ |inner ℝ v (∑ i : Fin n, X i ω)|} := by
      intro ω hω
      simp only [mem_ofPred_eq, mem_iUnion] at hω ⊢
      set x := ∑ i : Fin n, X i ω
      have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le ht_pos hω
      let u := (‖x‖⁻¹) • x
      have hu : ‖u‖ = 1 := by
        simp [u, norm_smul, hx_pos.ne']
      obtain ⟨v, hvN, hdist⟩ := hNcov u hu
      have h1 : ‖x‖ = inner ℝ u x := by
        simp [u, inner_smul_left]
        field_simp [hx_pos.ne']
      have h2 : inner ℝ u x = inner ℝ v x + inner ℝ (u - v) x := by
        rw [← inner_add_left]; congr 1; abel
      have h3 : inner ℝ (u - v) x ≤ (1 / 2) * ‖x‖ := by
        calc inner ℝ (u - v) x ≤ ‖u - v‖ * ‖x‖ := real_inner_le_norm _ _
          _ ≤ (1 / 2) * ‖x‖ := mul_le_mul_of_nonneg_right hdist (norm_nonneg x)
      have h4 : ‖x‖ / 2 ≤ |inner ℝ v x| := by
        linarith [le_abs_self (inner ℝ v x)]
      exact ⟨v, hvN, by linarith⟩
    have hterm : ∀ v ∈ N, μ.real {ω | t / 2 ≤ |inner ℝ v (∑ i : Fin n, X i ω)|} ≤
        2 * Real.exp (-min (t ^ 2 / (64 * (n : ℝ) * K ^ 2)) (t / (8 * K))) := by
      intro v hv
      have hmin_eq : min ((t / 2) ^ 2 / (16 * (n : ℝ) * K ^ 2)) ((t / 2) / (4 * K)) =
          min (t ^ 2 / (64 * (n : ℝ) * K ^ 2)) (t / (8 * K)) := by
        congr 1 <;> ring
      rw [← hmin_eq]
      by_cases hv0 : v = 0
      · subst hv0
        have hempty : {ω | t / 2 ≤ |inner ℝ (0 : EuclideanSpace ℝ (Fin d)) (∑ i : Fin n, X i ω)|} = ∅ := by
          ext ω; simp; linarith
        rw [hempty, measureReal_empty]
        positivity
      · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        let w := (‖v‖⁻¹) • v
        have hw : ‖w‖ = 1 := by
          simp [w, norm_smul, hvpos.ne']
        have hsubw : {ω | t / 2 ≤ |inner ℝ v (∑ i : Fin n, X i ω)|} ⊆
            {ω | t / 2 ≤ |inner ℝ w (∑ i : Fin n, X i ω)|} := by
          intro ω hω
          simp only [mem_ofPred_eq] at hω ⊢
          have heq : inner ℝ v (∑ i : Fin n, X i ω) = ‖v‖ * inner ℝ w (∑ i : Fin n, X i ω) := by
            simp [w, inner_smul_left]; field_simp [hvpos.ne']
          rw [heq, abs_mul, abs_of_pos hvpos] at hω
          calc t / 2 ≤ ‖v‖ * |inner ℝ w (∑ i : Fin n, X i ω)| := hω
            _ ≤ 1 * |inner ℝ w (∑ i : Fin n, X i ω)| :=
                mul_le_mul_of_nonneg_right (hNnorm v hv) (abs_nonneg _)
            _ = |inner ℝ w (∑ i : Fin n, X i ω)| := one_mul _
        exact (measureReal_mono hsubw (measure_ne_top μ _)).trans
          (directional_bernstein d n X K hK hind hX w hw (t / 2) (by linarith))
    calc μ.real {ω | t ≤ ‖∑ i : Fin n, X i ω‖}
        ≤ μ.real (⋃ v ∈ N, {ω | t / 2 ≤ |inner ℝ v (∑ i : Fin n, X i ω)|}) :=
          measureReal_mono hsub (measure_ne_top μ _)
      _ ≤ ∑ v ∈ N, μ.real {ω | t / 2 ≤ |inner ℝ v (∑ i : Fin n, X i ω)|} :=
          measureReal_biUnion_finset_le N _
      _ ≤ ∑ _v ∈ N, 2 * Real.exp (-min (t ^ 2 / (64 * (n : ℝ) * K ^ 2)) (t / (8 * K))) :=
          Finset.sum_le_sum hterm
      _ = (N.card : ℝ) * (2 * Real.exp (-min (t ^ 2 / (64 * (n : ℝ) * K ^ 2)) (t / (8 * K)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (5 : ℝ) ^ d * (2 * Real.exp (-min (t ^ 2 / (64 * (n : ℝ) * K ^ 2)) (t / (8 * K)))) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hNcard
      _ = 2 * (5 : ℝ) ^ d * Real.exp (-min (t ^ 2 / (64 * (n : ℝ) * K ^ 2)) (t / (8 * K))) := by
          ring

end OMA_mo_252607_c2_aux

theorem OMA.solution : type_of% @OMA.S_mo_252607_c2.main := by
  open OMA_mo_252607_c2_aux in
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Ω _ μ _
    refine ⟨?_, ?_⟩
    · refine ⟨isSubExpRV_zero μ, psi1Norm_zero μ, ?_, ?_⟩
      · intro Y hY
        refine ⟨psi1Norm_nonneg μ Y, psi1Norm_eq_zero_iff hY,
          fun a => isSubExpRV_const_mul hY a, integrable_of_isSubExpRV hY, ?_⟩
        intro K hK hle
        have hmem := mem_psi1Set_of_psi1Norm_le hY hK hle
        exact ⟨fun t _ => tail_bound_of_mem hmem (t := t), fun k => moment_bound_of_mem hY.1 hmem k⟩
      · intro Y Z hY hZ
        exact isSubExpRV_add hY hZ
    · intro d
      refine ⟨isSubExpVec_zero μ d, vecPsi1Norm_zero μ d, ?_, ?_⟩
      · intro X
        refine ⟨isSubExpVec_iff_coords X, fun hX =>
          ⟨vecPsi1Norm_nonneg hX, vecPsi1Norm_eq_zero_iff hX,
            fun a => isSubExpVec_smul hX a⟩⟩
      · intro X Y hX hY
        exact isSubExpVec_add hX hY
  · intro Ω _ μ _ n Y K hK hind hY
    refine ⟨?_, fun t ht => univariate_bernstein n Y K hK hind hY t ht⟩
    intro i lam hlam
    exact mgf_le_exp_four_sq hK (hY i).1 (hY i).2.1 (hY i).2.2 hlam
  · intro Ω _ μ _ d n X K hK hind hX v hv t ht
    exact directional_bernstein d n X K hK hind hX v hv t ht
  · intro Ω _ μ _ d n X K hK hind hX t ht
    exact euclidean_bernstein d n X K hK hind hX t ht
  · intro Ω _ μ _ d X t B hB
    have heq : {ω | ∃ i : Fin d, t ≤ |X i ω|} = ⋃ i : Fin d, {ω | t ≤ |X i ω|} := by
      ext ω; simp
    rw [heq]
    calc μ.real (⋃ i : Fin d, {ω | t ≤ |X i ω|})
        ≤ ∑ i : Fin d, μ.real {ω | t ≤ |X i ω|} := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : Fin d, B := Finset.sum_le_sum fun i _ => hB i
      _ = (d : ℝ) * B := by simp [Finset.sum_const, nsmul_eq_mul]
