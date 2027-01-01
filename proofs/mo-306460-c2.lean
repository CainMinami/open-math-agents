import OMAStatements.S_mo_306460_c2

open MeasureTheory ProbabilityTheory OMA.S_mo_306460_c2

namespace ArgmaxBounds

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma moments {Y : Ω → ℝ} (hY : Measurable Y)
    (hy : ∀ x, Y x ∈ Set.Icc (0 : ℝ) 1)
    {S E : Set Ω} (hs : MeasurableSet S) (he : MeasurableSet E)
    {η q : ℝ} (hη : 0 ≤ η) (hq : P.real E ≤ q)
    (h : ∀ᵐ x ∂P, x ∉ E → |Y x - S.indicator (fun _ => (1 : ℝ)) x| ≤ η) :
    |(∫ x, Y x ∂P) - P.real S| ≤ η + q ∧
    |variance Y P - P.real S * (1 - P.real S)| ≤ 2 * (η + q) := by
  let B := S.indicator (fun _ => (1 : ℝ))
  let C := E.indicator (fun _ => (1 : ℝ))
  have h2 := memLp_of_bounded (Filter.Eventually.of_forall hy) hY.aestronglyMeasurable 2 (μ := P)
  have hi := h2.integrable (by norm_num)
  have bi : Integrable B P := (integrable_const _).indicator hs
  have ci : Integrable C P := (integrable_const _).indicator he
  have hd : (∫ x, |Y x - B x| ∂P) ≤ η + q := by
    calc
      _ ≤ ∫ x, η + C x ∂P := by
        apply integral_mono_ae (hi.sub bi).abs ((integrable_const _).add ci)
        filter_upwards [h] with x hx
        obtain ⟨hl, hu⟩ := hy x
        change |Y x - B x| ≤ η + C x
        by_cases hxE : x ∈ E
        · simp only [C, Set.indicator_of_mem hxE, B]
          by_cases hxS : x ∈ S
          · rw [Set.indicator_of_mem hxS, abs_le]; constructor <;> linarith
          · rw [Set.indicator_of_notMem hxS, abs_le]; constructor <;> linarith
        · rw [show C x = 0 from Set.indicator_of_notMem hxE _, add_zero]
          exact hx hxE
      _ ≤ _ := by
        rw [integral_add (integrable_const _) ci]
        simp only [C, integral_indicator_const _ he, smul_eq_mul, mul_one,
          integral_const, probReal_univ, one_mul]
        exact add_le_add le_rfl hq
  have hm : |(∫ x, Y x ∂P) - P.real S| ≤ η + q := by
    have hb : (∫ x, B x ∂P) = P.real S := integral_indicator_one hs
    rw [← hb, ← integral_sub hi bi]
    exact abs_integral_le_integral_abs.trans hd
  refine ⟨hm, ?_⟩
  have hdiff : |(∫ x, Y x ∂P) - ∫ x, Y x ^ 2 ∂P| ≤ η + q := by
    rw [← integral_sub hi h2.integrable_sq]
    refine abs_integral_le_integral_abs.trans ((integral_mono
      (hi.sub h2.integrable_sq).abs (hi.sub bi).abs ?_).trans hd)
    intro x
    change |Y x - Y x ^ 2| ≤ |Y x - B x|
    obtain ⟨hl, hu⟩ := hy x
    rw [abs_of_nonneg (show 0 ≤ Y x - Y x ^ 2 by nlinarith)]
    by_cases hx : x ∈ S
    · rw [show B x = 1 from Set.indicator_of_mem hx _, abs_of_nonpos (by linarith)]
      nlinarith [sq_nonneg (1 - Y x)]
    · rw [show B x = 0 from Set.indicator_of_notMem hx _, sub_zero, abs_of_nonneg hl]
      nlinarith
  have lo : 0 ≤ ∫ x, Y x ∂P := integral_nonneg fun x => (hy x).1
  have up : (∫ x, Y x ∂P) ≤ 1 := by
    simpa using integral_mono hi (integrable_const (1 : ℝ)) (fun x => (hy x).2)
  have hf : |1 - (∫ x, Y x ∂P) - P.real S| ≤ 1 := by
    have hp : P.real S ≤ 1 := measureReal_le_one
    have hp' : 0 ≤ P.real S := measureReal_nonneg
    rw [abs_le]; constructor <;> linarith
  have hc := mul_le_mul hm hf (abs_nonneg _) ((abs_nonneg _).trans hm)
  rw [← abs_mul, mul_one, abs_le] at hc
  rw [abs_le] at hdiff
  rw [variance_eq_sub h2]
  change |(∫ x, Y x ^ 2 ∂P) - (∫ x, Y x ∂P) ^ 2 - _| ≤ _
  rw [abs_le]; constructor <;> linarith

private lemma tail {R : Ω → ℝ} (hg : HasGaussianLaw R P)
    {v t : ℝ} (ht : 0 ≤ t) (hm : (∫ x, R x ∂P) ≤ 0)
    (hv : variance R P ≤ v) (b : ℝ) :
    P.real {x | b ≤ R x} ≤ Real.exp (-t * b + v * t ^ 2 / 2) := by
  have he := mgf_gaussianReal hg.map_eq_gaussianReal t
  have hi := mgf_pos_iff.mp (he.symm ▸ Real.exp_pos _ : 0 < mgf R P t)
  refine (measure_ge_le_exp_mul_mgf b ht hi).trans ?_
  rw [he, ← Real.exp_add, Real.exp_le_exp, Real.coe_toNNReal _ (variance_nonneg _ _)]
  linarith [mul_nonpos_of_nonpos_of_nonneg hm ht, mul_le_mul_of_nonneg_right hv (sq_nonneg t)]

end ArgmaxBounds


open ArgmaxBounds

theorem OMA.solution : type_of% @OMA.S_mo_306460_c2.main := by
  intro n hn P hP I hI hmax v a η t _ ha hη ht hm hv
  let S := gap n ⁻¹' Set.Ioi (0 : ℝ)
  let T := gap n ⁻¹' Set.Icc (-a) a
  let F := fun i : Fin (n + 1) => {x : Grid n | a * η ≤ residual i x}
  have hg : HasGaussianLaw (gap n) P :=
    (IsGaussian.hasGaussianLaw_id (μ := P)).map (gap n)
  have hmap : P.map (gap n) = endpointLaw P := hg.map_eq_gaussianReal
  have hS : MeasurableSet S := (gap n).measurable measurableSet_Ioi
  have hT : MeasurableSet T := (gap n).measurable measurableSet_Icc
  have hF : ∀ i, MeasurableSet (F i) := fun i =>
    measurableSet_le measurable_const (residual i).measurable
  have hbad : P.real (T ∪ ⋃ i, F i) ≤ P.real T +
      (n + 1 : ℝ) * Real.exp (-t * (a * η) + v * t ^ 2 / 2) := by
    refine (measureReal_union_le _ _).trans (add_le_add le_rfl
      ((measureReal_iUnion_fintype_le F).trans ?_))
    have hi : ∀ i, P.real (F i) ≤ Real.exp (-t * (a * η) + v * t ^ 2 / 2) := by
      intro i
      exact tail (R := residual i) ((IsGaussian.hasGaussianLaw_id (μ := P)).map (residual i))
        ht (hm i) (hv i) (a * η)
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  have hy : ∀ x, pos (I x) ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    unfold pos
    refine ⟨by positivity, (div_le_one (by positivity : (0 : ℝ) < n)).mpr ?_⟩
    exact_mod_cast Nat.le_of_lt_succ (I x).isLt
  dsimp only
  rw [← hmap, map_measureReal_apply (gap n).measurable measurableSet_Ioi,
    map_measureReal_apply (gap n).measurable measurableSet_Icc]
  refine moments ((measurable_of_finite pos).comp hI) hy hS
    (hT.union (MeasurableSet.iUnion hF)) hη hbad ?_
  filter_upwards [hmax] with x hx
  intro good
  have hout : gap n x ∉ Set.Icc (-a) a := fun h => good (Or.inl h)
  have hr : residual (I x) x < a * η :=
    lt_of_not_ge fun h => good (Or.inr (Set.mem_iUnion.mpr ⟨I x, h⟩))
  change x (I x) - x 0 - pos (I x) * gap n x < a * η at hr
  obtain ⟨hl, hu⟩ := hy x
  have hgx : gap n x = x (Fin.last n) - x 0 := rfl
  change |pos (I x) - S.indicator (fun _ => (1 : ℝ)) x| ≤ η
  by_cases hs : x ∈ S
  · rw [Set.indicator_of_mem hs, abs_of_nonpos (sub_nonpos.mpr hu)]
    change 0 < gap n x at hs
    have hlarge : a ≤ gap n x := le_of_not_gt fun h => hout ⟨by linarith, h.le⟩
    apply le_of_mul_le_mul_left _ ha
    nlinarith [hx (Fin.last n), mul_le_mul_of_nonneg_right hlarge (sub_nonneg.mpr hu)]
  · rw [Set.indicator_of_notMem hs, sub_zero, abs_of_nonneg hl]
    change ¬ 0 < gap n x at hs
    have hsmall : gap n x ≤ -a := le_of_not_gt fun h => hout ⟨h.le, by linarith⟩
    apply le_of_mul_le_mul_left _ ha
    nlinarith [hx 0, mul_le_mul_of_nonneg_left hsmall hl]

