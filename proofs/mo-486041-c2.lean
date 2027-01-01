import OMAStatements.S_mo_486041_c2

open Set MeasureTheory ProbabilityTheory Real OMA.S_mo_486041_c2
open scoped NNReal

private lemma time_bounds (w : W) (hw : w 0 = 0) (t : ℝ) (ht : 0 < t)
    (h : 1 ≤ w t) : 0 < exitTime 1 1 w ∧ exitTime 1 1 w ≤ t := by
  let S := insert (1 : ℝ) {s : ℝ | 0 ≤ s ∧ |w s| = 1}
  have hc : IsClosed S :=
    isClosed_singleton.union (isClosed_Ici.inter (isClosed_eq w.continuous.abs continuous_const))
  have hb : BddBelow S := by
    refine ⟨0, fun s hs => ?_⟩
    rcases hs with rfl | hs
    · norm_num
    · exact hs.1
  constructor
  · have hm : exitTime 1 1 w ∈ S := hc.csInf_mem (insert_nonempty _ _) hb
    rcases hm with he | hm
    · rw [he]; norm_num
    · exact lt_of_le_of_ne hm.1 (by
        intro he
        have := hm.2
        rw [← he, hw] at this
        norm_num at this)
  · obtain ⟨s, hs, he⟩ := intermediate_value_Icc ht.le w.continuous.continuousOn
      (show (1 : ℝ) ∈ Icc (w 0) (w t) from ⟨by rw [hw]; norm_num, h⟩)
    exact (csInf_le hb (show s ∈ S from Or.inr ⟨hs.1, by simp [he]⟩)).trans hs.2

private lemma mass (t : ℝ≥0) (ht : 0 < (t : ℝ)) :
    (√(2 * π * t))⁻¹ * exp (-(2 / (t : ℝ))) ≤
      (gaussianReal 0 t).real (Icc 1 2) := by
  have hn : t ≠ 0 := by intro he; simp [he] at ht
  rw [Measure.real, gaussianReal_apply_eq_integral _ hn,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  let c := (√(2 * π * t))⁻¹ * exp (-(2 / (t : ℝ)))
  calc
    _ = ∫ _x in Icc (1 : ℝ) 2, c := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
      norm_num [c]
    _ ≤ _ := by
      refine setIntegral_mono_on (integrableOn_const isCompact_Icc.measure_lt_top.ne)
        (integrable_gaussianPDFReal _ _).integrableOn measurableSet_Icc ?_
      intro x hx
      unfold c gaussianPDFReal
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      rw [sub_zero]
      field_simp
      nlinarith [hx.1, hx.2]

theorem OMA.solution : type_of% @OMA.S_mo_486041_c2.main := by
  intro P inst hP hall
  let u : ℝ × ℝ → ℝ := fun z => exp (2 / z.1)
  have hu : ContinuousOn u (boundary 1 1) := by
    intro z hz
    exact Real.continuous_exp.continuousAt.comp_continuousWithinAt
      (f := fun z : ℝ × ℝ => 2 / z.1) (continuousWithinAt_const.div continuous_fst.continuousWithinAt hz.1.ne')
  have hi := (hall 1 1 one_pos one_pos u hu).1 0 (by constructor <;> norm_num)
  let f := payoff 1 1 u
  have hf : ∀ w, 0 ≤ f w := fun w => (exp_pos _).le
  let a := (∫ w, f w ∂P 0) + 1
  have ha : 0 < a := add_pos_of_nonneg_of_pos (integral_nonneg hf) one_pos
  let t : ℝ≥0 := ⟨(a⁻¹ ^ 2) / (2 * π), by positivity⟩
  have ht : 0 < (t : ℝ) := by change 0 < a⁻¹ ^ 2 / (2 * π); positivity
  have he : (√(2 * π * t))⁻¹ = a := by
    have he' : 2 * π * (t : ℝ) = a⁻¹ ^ 2 := by
      change 2 * π * (a⁻¹ ^ 2 / (2 * π)) = _
      field_simp
    rw [he', Real.sqrt_sq (by positivity), inv_inv]
  have hB : IsBrownianReal (fun (s : ℝ≥0) (w : W) => w s) (P 0) := by
    simpa using hP 0
  let A := {w : W | w t ∈ Icc (1 : ℝ) 2}
  have hm : MeasurableSet A :=
    measurableSet_Icc.preimage (continuous_eval_const (t : ℝ)).measurable
  have hl : P 0 A = gaussianReal 0 t (Icc 1 2) :=
    (hB.hasLaw_eval t).measure_eq (p := fun x => x ∈ Icc 1 2) measurableSet_Icc
  have hp : a * exp (-(2 / (t : ℝ))) ≤ (P 0).real A := by
    rw [Measure.real, hl, ← he]
    exact mass t ht
  have hle : a ≤ ∫ w, f w ∂P 0 := by
    calc
      a = a * exp (-(2 / (t : ℝ))) * exp (2 / (t : ℝ)) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ (P 0).real A * exp (2 / (t : ℝ)) :=
        mul_le_mul_of_nonneg_right hp (exp_pos _).le
      _ = ∫ _w in A, exp (2 / (t : ℝ)) ∂P 0 := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ w in A, f w ∂P 0 := by
        refine setIntegral_mono_on_ae (integrable_const _) hi.integrableOn hm ?_
        filter_upwards [hB.eval_zero_ae_eq_zero] with w hw
        intro hwA
        have hb := time_bounds w (by simpa using hw) t ht hwA.1
        exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (by norm_num) hb.1 hb.2)
      _ ≤ _ := setIntegral_le_integral hi (ae_of_all _ hf)
  exact (not_lt_of_ge hle) (lt_add_one _)
