import OMAStatements.S_mo_224090_c2

namespace OMA.S_mo_224090_c2

open MeasureTheory Set

private lemma indicator_memLp {μ : Measure ℝ} [IsFiniteMeasure μ]
    {E : Set ℝ} (hE : MeasurableSet E) (c : ℝ) :
    MemLp (E.indicator fun _ => c) 2 μ := by
  refine MemLp.of_bound ((aestronglyMeasurable_const).indicator hE) |c| ?_
  filter_upwards with t
  by_cases ht : t ∈ E
  · simp [ht]
  · simp [ht]

private lemma upper_part {T : ℝ} {a b : ℝ → ℝ} {g : ℝ ≃ₜ ℝ}
    (ha_lp : MemLp a 2 (volume.restrict (Ioo 0 T)))
    (hb_m : AEStronglyMeasurable b (volume.restrict (Ioo 0 T)))
    (ha0 : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), 0 ≤ a t)
    (htest : ∀ w : ℝ → ℝ, MemLp w 2 (volume.restrict (Ioo 0 T)) →
      Integrable (fun t ↦ (a t - |w t|) * (b t - g.symm |w t|)) (volume.restrict (Ioo 0 T)) ∧
      0 ≤ ∫ t, (a t - |w t|) * (b t - g.symm |w t|) ∂(volume.restrict (Ioo 0 T))) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), b t ≤ g.symm (a t) := by
  set μ := volume.restrict (Ioo 0 T)
  have : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  let a' := ha_lp.aestronglyMeasurable.mk a
  let b' := hb_m.mk b
  have ha'm : Measurable a' := ha_lp.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hb'm : Measurable b' := hb_m.stronglyMeasurable_mk.measurable
  have ha_eq : a =ᵐ[μ] a' := ha_lp.aestronglyMeasurable.ae_eq_mk
  have hb_eq : b =ᵐ[μ] b' := hb_m.ae_eq_mk
  have hpiece : ∀ (M k : ℕ),
      μ {t | 0 ≤ a' t ∧ a' t ≤ (M : ℝ) ∧ g.symm (a' t) + 1 / ((k : ℝ) + 1) ≤ b' t} = 0 := by
    intro M k
    set δ : ℝ := 1 / ((k : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    set E := {t | 0 ≤ a' t ∧ a' t ≤ (M : ℝ) ∧ g.symm (a' t) + δ ≤ b' t}
    have hEm : MeasurableSet E := by
      have h1 : MeasurableSet {t | 0 ≤ a' t} := measurableSet_le measurable_const ha'm
      have h2 : MeasurableSet {t | a' t ≤ (M : ℝ)} := measurableSet_le ha'm measurable_const
      have h3 : MeasurableSet {t | g.symm (a' t) + δ ≤ b' t} :=
        measurableSet_le ((g.symm.continuous.measurable.comp ha'm).add measurable_const) hb'm
      exact h1.inter (h2.inter h3)
    have huc : UniformContinuousOn g.symm (Icc 0 ((M : ℝ) + 1)) :=
      isCompact_Icc.uniformContinuousOn_of_continuous g.symm.continuous.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨ε₀, hε₀, hε_prop⟩ := huc (δ / 2) (by linarith)
    set ε : ℝ := min (ε₀ / 2) 1
    have hε_pos : 0 < ε := lt_min (by linarith) zero_lt_one
    have hε_le1 : ε ≤ 1 := min_le_right _ _
    have hε_lt : ε < ε₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    let w : ℝ → ℝ := fun t => a t + E.indicator (fun _ => ε) t
    have hw_lp : MemLp w 2 μ := ha_lp.add (indicator_memLp hEm ε)
    obtain ⟨hint, hnonneg⟩ := htest w hw_lp
    have hbound : (fun t => (a t - |w t|) * (b t - g.symm |w t|)) ≤ᵐ[μ]
        E.indicator (fun _ => -(ε * (δ / 2))) := by
      filter_upwards [ha0, ha_eq, hb_eq] with t ht0 hta htb
      by_cases htE : t ∈ E
      · rw [indicator_of_mem htE]
        have hw_val : w t = a t + ε := by simp [w, indicator_of_mem htE]
        rcases htE with ⟨ha'0, ha'M, hbg⟩
        have hwa : |w t| = a' t + ε := by
          rw [hw_val, hta, abs_of_nonneg (by linarith)]
        have hdist : dist (a' t + ε) (a' t) < ε₀ := by
          rw [Real.dist_eq]
          simpa [abs_of_pos hε_pos] using hε_lt
        have hgd : dist (g.symm (a' t + ε)) (g.symm (a' t)) < δ / 2 :=
          hε_prop (a' t + ε) ⟨by linarith, by linarith⟩ (a' t) ⟨ha'0, by linarith⟩ hdist
        rw [Real.dist_eq, abs_lt] at hgd
        rw [hwa, hta, htb]
        nlinarith
      · rw [indicator_of_notMem htE]
        have hw_val : w t = a t := by simp [w, indicator_of_notMem htE]
        rw [hw_val, abs_of_nonneg ht0, sub_self, zero_mul]
    have hint2 : Integrable (E.indicator fun _ => -(ε * (δ / 2))) μ :=
      (integrable_const _).indicator hEm
    have hle := integral_mono_ae hint hint2 hbound
    rw [integral_indicator_const _ hEm, smul_eq_mul, Measure.real] at hle
    have hμ0 : (μ E).toReal = 0 := by
      have hnn : 0 ≤ (μ E).toReal := ENNReal.toReal_nonneg
      have hprod : 0 < ε * (δ / 2) := mul_pos hε_pos (half_pos hδ)
      nlinarith
    exact (ENNReal.toReal_eq_zero_iff (μ E)).mp hμ0 |>.resolve_right (measure_ne_top μ E)
  have hunion : ∀ᵐ t ∂μ, ∀ (M k : ℕ),
      ¬ (0 ≤ a' t ∧ a' t ≤ (M : ℝ) ∧ g.symm (a' t) + 1 / ((k : ℝ) + 1) ≤ b' t) := by
    rw [ae_all_iff]
    intro M
    rw [ae_all_iff]
    intro k
    exact (ae_iff.mpr (by simpa using hpiece M k))
  filter_upwards [ha0, ha_eq, hb_eq, hunion] with t ht0 hta htb hu
  by_contra hlt
  push Not at hlt
  obtain ⟨M, hM⟩ := exists_nat_ge (a' t)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
  exact hu M k ⟨by linarith [hta], hM, by rw [← hta, ← htb]; linarith [hk]⟩

private lemma lower_part {T : ℝ} {a b : ℝ → ℝ} {g : ℝ ≃ₜ ℝ}
    (hg0 : g 0 = 0)
    (ha_lp : MemLp a 2 (volume.restrict (Ioo 0 T)))
    (hb_m : AEStronglyMeasurable b (volume.restrict (Ioo 0 T)))
    (ha0 : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), 0 ≤ a t)
    (hb0 : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), 0 ≤ b t)
    (htest : ∀ w : ℝ → ℝ, MemLp w 2 (volume.restrict (Ioo 0 T)) →
      Integrable (fun t ↦ (a t - |w t|) * (b t - g.symm |w t|)) (volume.restrict (Ioo 0 T)) ∧
      0 ≤ ∫ t, (a t - |w t|) * (b t - g.symm |w t|) ∂(volume.restrict (Ioo 0 T))) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), g.symm (a t) ≤ b t := by
  set μ := volume.restrict (Ioo 0 T)
  have : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have hgs0 : g.symm 0 = 0 := by
    calc g.symm 0 = g.symm (g 0) := by rw [hg0]
      _ = 0 := g.symm_apply_apply 0
  let a' := ha_lp.aestronglyMeasurable.mk a
  let b' := hb_m.mk b
  have ha'm : Measurable a' := ha_lp.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hb'm : Measurable b' := hb_m.stronglyMeasurable_mk.measurable
  have ha_eq : a =ᵐ[μ] a' := ha_lp.aestronglyMeasurable.ae_eq_mk
  have hb_eq : b =ᵐ[μ] b' := hb_m.ae_eq_mk
  have hpiece : ∀ (m M k : ℕ),
      μ {t | 1 / ((m : ℝ) + 1) ≤ a' t ∧ a' t ≤ (M : ℝ) ∧
        b' t + 1 / ((k : ℝ) + 1) ≤ g.symm (a' t)} = 0 := by
    intro m M k
    set η : ℝ := 1 / ((m : ℝ) + 1)
    set δ : ℝ := 1 / ((k : ℝ) + 1)
    have hη : 0 < η := by positivity
    have hδ : 0 < δ := by positivity
    set E := {t | η ≤ a' t ∧ a' t ≤ (M : ℝ) ∧ b' t + δ ≤ g.symm (a' t)}
    have hEm : MeasurableSet E := by
      have h1 : MeasurableSet {t | η ≤ a' t} := measurableSet_le measurable_const ha'm
      have h2 : MeasurableSet {t | a' t ≤ (M : ℝ)} := measurableSet_le ha'm measurable_const
      have h3 : MeasurableSet {t | b' t + δ ≤ g.symm (a' t)} :=
        measurableSet_le (hb'm.add measurable_const) (g.symm.continuous.measurable.comp ha'm)
      exact h1.inter (h2.inter h3)
    have huc : UniformContinuousOn g.symm (Icc 0 (M : ℝ)) :=
      isCompact_Icc.uniformContinuousOn_of_continuous g.symm.continuous.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨ε₀, hε₀, hε_prop⟩ := huc (δ / 2) (by linarith)
    set ε : ℝ := min (ε₀ / 2) η
    have hε_pos : 0 < ε := lt_min (by linarith) hη
    have hε_leη : ε ≤ η := min_le_right _ _
    have hε_lt : ε < ε₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    let w : ℝ → ℝ := fun t => a t + E.indicator (fun _ => -ε) t
    have hw_lp : MemLp w 2 μ := ha_lp.add (indicator_memLp hEm (-ε))
    obtain ⟨hint, hnonneg⟩ := htest w hw_lp
    have hbound : (fun t => (a t - |w t|) * (b t - g.symm |w t|)) ≤ᵐ[μ]
        E.indicator (fun _ => -(ε * (δ / 2))) := by
      filter_upwards [ha0, ha_eq, hb_eq] with t ht0 hta htb
      by_cases htE : t ∈ E
      · rw [indicator_of_mem htE]
        have hw_val : w t = a t - ε := by
          simp [w, indicator_of_mem htE, sub_eq_add_neg]
        rcases htE with ⟨ha'η, ha'M, hbg⟩
        have hwa : |w t| = a' t - ε := by
          rw [hw_val, hta, abs_of_nonneg (by linarith)]
        have hdist : dist (a' t - ε) (a' t) < ε₀ := by
          rw [Real.dist_eq]
          have : a' t - ε - a' t = -ε := by ring
          rw [this, abs_neg, abs_of_pos hε_pos]
          exact hε_lt
        have hgd : dist (g.symm (a' t - ε)) (g.symm (a' t)) < δ / 2 :=
          hε_prop (a' t - ε) ⟨by linarith, by linarith⟩ (a' t) ⟨by linarith, ha'M⟩ hdist
        rw [Real.dist_eq, abs_lt] at hgd
        rw [hwa, hta, htb]
        nlinarith
      · rw [indicator_of_notMem htE]
        have hw_val : w t = a t := by simp [w, indicator_of_notMem htE]
        rw [hw_val, abs_of_nonneg ht0, sub_self, zero_mul]
    have hint2 : Integrable (E.indicator fun _ => -(ε * (δ / 2))) μ :=
      (integrable_const _).indicator hEm
    have hle := integral_mono_ae hint hint2 hbound
    rw [integral_indicator_const _ hEm, smul_eq_mul, Measure.real] at hle
    have hμ0 : (μ E).toReal = 0 := by
      have hnn : 0 ≤ (μ E).toReal := ENNReal.toReal_nonneg
      have hprod : 0 < ε * (δ / 2) := mul_pos hε_pos (half_pos hδ)
      nlinarith
    exact (ENNReal.toReal_eq_zero_iff (μ E)).mp hμ0 |>.resolve_right (measure_ne_top μ E)
  have hunion : ∀ᵐ t ∂μ, ∀ (m M k : ℕ),
      ¬ (1 / ((m : ℝ) + 1) ≤ a' t ∧ a' t ≤ (M : ℝ) ∧
        b' t + 1 / ((k : ℝ) + 1) ≤ g.symm (a' t)) := by
    rw [ae_all_iff]
    intro m
    rw [ae_all_iff]
    intro M
    rw [ae_all_iff]
    intro k
    exact (ae_iff.mpr (by simpa using hpiece m M k))
  filter_upwards [ha0, hb0, ha_eq, hb_eq, hunion] with t ht0 htb0 hta htb hu
  rcases eq_or_lt_of_le ht0 with ha_zero | ha_pos
  · rw [← ha_zero, hgs0]
    exact htb0
  · by_contra hlt
    push Not at hlt
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt ha_pos
    obtain ⟨M, hM⟩ := exists_nat_ge (a' t)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
    exact hu m M k ⟨by linarith [hta], hM, by rw [← hta, ← htb]; linarith [hk]⟩

end OMA.S_mo_224090_c2

theorem OMA.solution : type_of% @OMA.S_mo_224090_c2.main := by
  intro T _ a b g μ hg0 ha_lp hb_m ha0 hb0 htest
  have h1 := OMA.S_mo_224090_c2.upper_part ha_lp hb_m ha0 htest
  have h2 := OMA.S_mo_224090_c2.lower_part hg0 ha_lp hb_m ha0 hb0 htest
  filter_upwards [h1, h2] with t ht1 ht2
  exact le_antisymm ht1 ht2
