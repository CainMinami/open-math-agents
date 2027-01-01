import OMAStatements.S_mo_476225_c2

open Set Filter FormalMultilinearSeries OMA.S_mo_476225_c2
open scoped Topology NNReal ENNReal

private theorem expansion {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f disk) :
    ∃ a : ℕ → ℂ, 1 ≤ (ofScalars ℂ a).radius ∧ EqOn f (series a) disk := by
  let a := fun n : ℕ => (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0
  have hs (z : ℂ) (hz : z ∈ disk) : HasSum (fun n => a n * z ^ n) (f z) := by
    simpa only [a, sub_zero, smul_eq_mul, mul_left_comm, mul_comm, mul_assoc] using
      Complex.hasSum_taylorSeries_on_ball hf hz
  refine ⟨a, ENNReal.le_of_forall_nnreal_lt fun r hr => ?_, fun z hz => (hs z hz).tsum_eq.symm⟩
  have hr' : (r : ℝ) < 1 := by exact_mod_cast hr
  have hz : (r : ℂ) ∈ disk := by simpa [disk, Metric.mem_ball] using hr'
  apply FormalMultilinearSeries.le_radius_of_summable_norm
  simpa [ofScalars_norm, norm_mul, norm_pow] using (hs r hz).summable.norm

private theorem power {a : ℕ → ℂ} (ha : 1 ≤ (ofScalars ℂ a).radius) :
    HasFPowerSeriesOnBall (series a) (ofScalars ℂ a) 0 1 := by
  have e : series a = (ofScalars ℂ a).sum := by
    funext z
    exact (ofScalars_sum_eq a z).symm
  rw [e]
  exact ⟨ha, one_pos, fun {y} hy => by
    rw [zero_add]
    exact (ofScalars ℂ a).hasSum (Metric.eball_subset_eball ha hy)⟩

private theorem unitBall : Metric.eball (0 : ℂ) 1 = disk := by
  simpa [disk] using (Metric.eball_coe (x := (0 : ℂ)) (ε := (1 : ℝ≥0)))

private theorem mahlerResidualLimit {a : ℕ → ℂ} {f g : ℂ → ℂ} {V : Set (ℂ × ℂ)}
    {F : ℂ × ℂ → ℂ} {z : ℂ} (ha : 1 ≤ (ofScalars ℂ a).radius)
    (he : EqOn f (series a) disk) (hv : IsOpen V) (hF : DifferentiableOn ℂ F V)
    (hz : z ∈ disk) (hg : g z ∈ disk) (hm : (z, f z) ∈ V) :
    Tendsto (fun N => truncSum a N (g z) - F (z, truncSum a N z)) atTop
      (𝓝 (f (g z) - F (z, f z))) := by
  have ht (w : ℂ) (hw : w ∈ disk) :
      Tendsto (fun N => truncSum a N w) atTop (𝓝 (f w)) := by
    rw [he hw]
    have h := (power ha).hasSum (y := w) (unitBall.symm ▸ hw)
    simp only [zero_add, ofScalars_apply_eq, smul_eq_mul] at h
    exact h.tendsto_sum_nat
  exact (ht _ hg).sub ((hF.continuousOn.continuousAt (hv.mem_nhds hm)).tendsto.comp
    (tendsto_const_nhds.prodMk_nhds (ht z hz)))

theorem OMA.solution : type_of% @OMA.S_mo_476225_c2.main := by
  intro U g V F _ _ hg _ hv hF S _ hd f
  constructor
  · rintro ⟨hf, h⟩
    obtain ⟨a, ha, he⟩ := expansion hf
    refine ⟨a, ⟨⟨ha, ?_, ?_⟩, he⟩, ?_⟩
    · intro z hz
      rw [← he hz.2.1]
      exact (h z hz).1
    · intro z _
      have ht := mahlerResidualLimit (g := g) ha he hv hF z.property.2.1 z.property.2.2 (h z z.property).1
      rw [(h z z.property).2, sub_self] at ht
      exact ht
    · rintro b ⟨hb, eb⟩
      apply ofScalars_series_injective ℂ ℂ
      apply (power hb.1).hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually
        (power ha).hasFPowerSeriesAt
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with z hz
      exact (eb hz).symm.trans (he hz)
  · rintro ⟨a, ⟨⟨ha, hm, ht⟩, he⟩, _⟩
    have han := (power ha).analyticOnNhd
    rw [unitBall] at han
    have hf : DifferentiableOn ℂ f disk := han.differentiableOn.congr fun _ hz => he hz
    have mem (z : overlap U g) : (z.val, f z) ∈ V := by
      rw [he z.property.2.1]
      exact hm z z.property
    have cg : Continuous (fun z : overlap U g => g z) :=
      hg.continuousOn.comp_continuous continuous_subtype_val fun z => z.property.1
    have cf : Continuous (fun z : overlap U g => f z) :=
      hf.continuousOn.comp_continuous continuous_subtype_val fun z => z.property.2.1
    have cl : Continuous (fun z : overlap U g => f (g z)) :=
      hf.continuousOn.comp_continuous cg fun z => z.property.2.2
    have cr : Continuous (fun z : overlap U g => F (z, f z)) :=
      hF.continuousOn.comp_continuous (continuous_subtype_val.prodMk cf) mem
    have eq := Continuous.ext_on hd cl cr (by
      intro z hz
      exact sub_eq_zero.mp (tendsto_nhds_unique
        (mahlerResidualLimit (g := g) ha he hv hF z.property.2.1 z.property.2.2 (mem z)) (ht z hz)))
    exact ⟨hf, fun z hz => ⟨mem ⟨z, hz⟩, congrFun eq ⟨z, hz⟩⟩⟩
