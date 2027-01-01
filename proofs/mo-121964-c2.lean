import OMAStatements.S_mo_121964_c2
open MeasureTheory ProbabilityTheory Set OMA.S_mo_121964_c2
open scoped NNReal ENNReal

private lemma reach (p : Plan) {a b x T : ℝ} (hab : a < b) (ht : 0 ≤ T)
    (h : b ≤ pos p a x T) : x ∈ hitBy p a b T := by
  have hc : Continuous (pos p a x) := by unfold pos; fun_prop
  exact intermediate_value_Icc ht hc.continuousOn
    (show b ∈ Icc (pos p a x 0) (pos p a x T) from
      ⟨by simpa [pos] using hab.le, h⟩)

private lemma early (p : Plan) {a b x t : ℝ} (hab : a < b)
    (hx : a + p.initial x < b) (ht : 0 ≤ t) (hu : t ≤ 1) :
    pos p a x t < b := by
  rw [pos, min_eq_left hu, max_eq_right (show t - 1 ≤ 0 by linarith),
    max_eq_right (show t - 2 ≤ 0 by linarith), min_eq_left zero_le_one]
  simp only [zero_mul, add_zero]
  rcases hu.eq_or_lt with h | h
  · simpa [h] using hx
  nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr hab),
    mul_nonneg ht (sub_nonneg.mpr hx.le)]

private lemma middle (p : Plan) {a x t : ℝ} (ht : 1 ≤ t) (hu : t ≤ 2) :
    pos p a x t = a + p.initial x + (t - 1) * p.next x := by
  rw [pos, min_eq_right ht, max_eq_left (sub_nonneg.mpr ht),
    min_eq_left (show t - 1 ≤ 1 by linarith), max_eq_right (show t - 2 ≤ 0 by linarith)]
  ring

private lemma posMass {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    0 < gaussianReal 0 v (Iio c) := by
  apply pos_iff_ne_zero.mpr
  intro h
  have H := gaussianReal_absolutelyContinuous' 0 hv h
  simp at H

theorem OMA.solution : type_of% @OMA.S_mo_121964_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro m n v w hv hw r s hrs
    constructor
    · exact ⟨by simp [Measure.add_apply, Measure.smul_apply, hrs]⟩
    · have hm : Measurable (r • gaussianPDF m v) :=
        measurable_const.mul (measurable_gaussianPDF m v)
      rw [withDensity_add_left hm, withDensity_smul r (measurable_gaussianPDF m v),
        withDensity_smul s (measurable_gaussianPDF n w),
        gaussianReal_of_var_ne_zero m hv, gaussianReal_of_var_ne_zero n hw]
  · intro Ω _ P _ X Y m n v w hv hw hi hX hY
    rw [gaussianReal_add_gaussianReal_of_indepFun hi hX hY,
      gaussianReal_of_var_ne_zero _ (show v + w ≠ 0 by positivity)]
  intro a b hab v hv
  let p : Plan := ⟨id, (b - a - ·), (b - a - ·)⟩
  let q : Plan := ⟨id, (b - a + ·), (b - a - ·)⟩
  have hsub : (gaussianReal 0 v).map (b - a - ·) = gaussianReal (b - a) v := by
    rw [gaussianReal_map_const_sub, sub_zero]
  have hadd : (gaussianReal 0 v).map (b - a + ·) = gaussianReal (b - a) v := by
    rw [gaussianReal_map_const_add, zero_add]
  have hp (x : ℝ) : pos p a x 2 = b := by
    rw [middle p (by norm_num) le_rfl]
    simp [p]; ring
  have hp2 : hitBy p a b 2 = univ :=
    eq_univ_of_forall fun x => ⟨2, by norm_num, hp x⟩
  have hq2 : hitBy q a b 2 = Ici 0 := by
    ext x
    constructor
    · rintro ⟨t, ⟨ht, hu⟩, he⟩
      change 0 ≤ x
      by_contra! hx
      rcases le_total t 1 with ht1 | ht1
      · exact (early q hab (show a + x < b by linarith) ht ht1).ne he
      rw [middle q ht1 hu] at he
      simp only [q, id_eq] at he
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht1) hx.le,
        mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hab.le)]
    · intro hx
      apply reach q hab (by norm_num)
      rw [middle q (by norm_num) le_rfl]
      change 0 ≤ x at hx
      simp only [q, id_eq]
      linarith
  have hf : firstAt p a b 2 = Iio (b - a) := by
    ext x
    constructor
    · rintro ⟨_, H⟩
      change x < b - a
      by_contra! hx
      have h : b ≤ pos p a x 1 := by
        rw [middle p le_rfl (by norm_num)]
        simp only [p, id_eq]; linarith
      obtain ⟨t, ⟨ht, hu⟩, he⟩ := reach p hab zero_le_one h
      exact H t ⟨ht, by linarith⟩ he
    · intro hx
      change x < b - a at hx
      refine ⟨hp x, ?_⟩
      rintro t ⟨ht, hu⟩
      rcases le_total t 1 with ht1 | ht1
      · exact (early p hab (show a + x < b by linarith) ht ht1).ne
      rw [middle p ht1 hu.le]
      simp only [p, id_eq]
      exact ne_of_lt (by nlinarith [mul_pos (sub_pos.mpr hu) (sub_pos.mpr hx)])
  refine ⟨p, q, ⟨measurable_id, by dsimp [p]; fun_prop, by dsimp [p]; fun_prop,
    Measure.map_id, hsub, hsub⟩, ⟨measurable_id, by dsimp [q]; fun_prop,
    by dsimp [q]; fun_prop, Measure.map_id, hadd, hsub⟩, ?_, ?_, ?_⟩
  · exact eq_univ_of_forall fun x => ⟨2, by norm_num, hp x⟩
  · apply eq_univ_of_forall
    intro x
    apply reach q hab (by norm_num)
    norm_num [pos, q]
    linarith
  rw [hp2, hq2, hf]
  refine ⟨measurableSet_Ici, measure_univ, lt_of_le_of_ne prob_le_one ?_,
    measurableSet_Iio, posMass hv _⟩
  intro h
  have H := (prob_compl_eq_zero_iff measurableSet_Ici).mpr h
  rw [compl_Ici] at H
  exact (posMass hv 0).ne' H
