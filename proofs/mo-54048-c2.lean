import OMAStatements.S_mo_54048_c2

open MeasureTheory Set OMA.S_mo_54048_c2
open scoped ENNReal

private lemma bisect {a b : ℝ} (hab : a ≤ b) (S : Set ℝ) (hS : MeasurableSet S)
    (hs : S ⊆ Ioc a b) :
    ∃ T ⊆ S, MeasurableSet T ∧ volume T = volume S * (1 / 2) := by
  have hi : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc a b) (volume.restrict S) :=
    integrableOn_const measure_Icc_lt_top.ne
  have hc := intervalIntegral.continuousOn_primitive hi
  simp only [setIntegral_const, measureReal_def, Measure.restrict_apply measurableSet_Ioc,
    smul_eq_mul, mul_one] at hc
  have hf : volume S ≠ ∞ := (lt_of_le_of_lt (measure_mono hs) measure_Ioc_lt_top).ne
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc hab hc (show (volume S).toReal / 2 ∈ _ by
    simp only [mem_Icc, Ioc_self, empty_inter, measure_empty, ENNReal.toReal_zero,
      inter_eq_self_of_subset_right hs]
    constructor <;> linarith [ENNReal.toReal_nonneg (a := volume S)])
  refine ⟨Ioc a x ∩ S, inter_subset_right, measurableSet_Ioc.inter hS, ?_⟩
  apply (ENNReal.toReal_eq_toReal_iff' (measure_mono inter_subset_right |>.trans_lt
    (lt_top_iff_ne_top.mpr hf) |>.ne) (ENNReal.mul_ne_top hf (by finiteness))).mp
  dsimp only at hx
  rw [hx, ENNReal.toReal_mul]
  simp [div_eq_mul_inv]

private lemma partnerOn {a b : ℝ} (hab : a ≤ b) (A : Set ℝ) (ha : MeasurableSet A) :
    ∃ B ⊆ Ioc a b, MeasurableSet B ∧ volume B = volume (Ioc a b) * (1 / 2) ∧
      volume (A ∩ B) = volume (A ∩ Ioc a b) * (1 / 2) := by
  obtain ⟨T, ht, mt, et⟩ := bisect hab (Ioc a b ∩ A) (measurableSet_Ioc.inter ha)
    inter_subset_left
  obtain ⟨U, hu, mu, eu⟩ := bisect hab (Ioc a b \ A) (measurableSet_Ioc.diff ha)
    sdiff_subset
  have hd : Disjoint T U := disjoint_left.mpr fun _ h k => (hu k).2 (ht h).2
  refine ⟨T ∪ U, union_subset (ht.trans inter_subset_left) (hu.trans sdiff_subset),
    mt.union mu, ?_, ?_⟩
  · rw [measure_union hd mu, et, eu, ← add_mul, measure_inter_add_sdiff _ ha]
  · have e : A ∩ (T ∪ U) = T := by
      ext x
      exact ⟨fun h => h.2.elim id (fun k => ((hu k).2 h.1).elim),
        fun h => ⟨(ht h).2, Or.inl h⟩⟩
    rw [e, et, inter_comm A]

private def L := Ioc (0 : ℝ) 1
private def R := Ioc (1 : ℝ) 2

private lemma ml : MeasurableSet L := measurableSet_Ioc
private lemma mr : MeasurableSet R := measurableSet_Ioc
private lemma vl : volume L = 1 := by norm_num [L, Real.volume_Ioc]
private lemma vr : volume R = 1 := by norm_num [R, Real.volume_Ioc]
private lemma sep : Disjoint L R :=
  disjoint_left.mpr fun _ h k => (not_lt_of_ge h.2) k.1

private noncomputable def mix (u v : ℝ≥0∞) : Measure ℝ :=
  u • volume.restrict L + v • volume.restrict R

private lemma valMix (u v : ℝ≥0∞) {S : Set ℝ} (h : MeasurableSet S) :
    mix u v S = u * volume (S ∩ L) + v * volume (S ∩ R) := by
  simp [mix, Measure.restrict_apply h]

private lemma probMix {u v : ℝ≥0∞} (h : u + v = 1) : IsProbabilityMeasure (mix u v) :=
  ⟨by simp [valMix u v MeasurableSet.univ, vl, vr, h]⟩

private lemma partner (A : Set ℝ) (ha : MeasurableSet A) :
    ∃ B, MeasurableSet B ∧ ∀ u v : ℝ≥0∞, u + v = 1 →
      mix u v B = 1 / 2 ∧ mix u v (A ∩ B) = mix u v A * (1 / 2) := by
  obtain ⟨T, ht, mt, et, ft⟩ := partnerOn (show (0 : ℝ) ≤ 1 by norm_num) A ha
  obtain ⟨U, hu, mu, eu, fu⟩ := partnerOn (show (1 : ℝ) ≤ 2 by norm_num) A ha
  change T ⊆ L at ht
  change U ⊆ R at hu
  have tl : (T ∪ U) ∩ L = T := by
    rw [union_inter_distrib_right, inter_eq_self_of_subset_left ht,
      (sep.symm.mono_left hu).inter_eq, union_empty]
  have ur : (T ∪ U) ∩ R = U := by
    rw [union_inter_distrib_right, inter_eq_self_of_subset_left hu,
      (sep.mono_left ht).inter_eq, empty_union]
  change volume T = volume L * _ at et
  change volume U = volume R * _ at eu
  refine ⟨_, mt.union mu, fun u v h => ⟨?_, ?_⟩⟩
  · rw [valMix u v (mt.union mu), tl, ur, et, eu, vl, vr, one_mul, ← add_mul, h, one_mul]
  · rw [valMix u v (ha.inter (mt.union mu)), valMix u v ha, inter_assoc, tl,
      inter_assoc A (T ∪ U), ur, ft, fu, add_mul, mul_assoc, mul_assoc v]
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_54048_c2.main := by
  let u := ENNReal.ofReal (1 / 3)
  let v := ENNReal.ofReal (2 / 3)
  have hu : u ≠ 0 := by norm_num [u]
  have hv : v ≠ 0 := by norm_num [v]
  have hs : u + v = 1 := by
    unfold u v
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have ht : v + u = 1 := (add_comm v u).trans hs
  let P := mix u v
  let Q := mix v u
  let C : Set (Set ℝ × Set ℝ) := {p | MeasurableSet p.1 ∧ MeasurableSet p.2 ∧
    P (p.1 ∩ p.2) = P p.1 * P p.2 ∧ Q (p.1 ∩ p.2) = Q p.1 * Q p.2}
  have fair : ∀ A, MeasurableSet A → ∃ B, (A, B) ∈ C ∧ P B = 1 / 2 ∧ Q B = 1 / 2 := by
    intro A ha
    obtain ⟨B, hb, h⟩ := partner A ha
    obtain ⟨ep, fp⟩ := h u v hs
    obtain ⟨eq, fq⟩ := h v u ht
    exact ⟨B, ⟨ha, hb, by unfold P; rw [ep]; exact fp,
      by unfold Q; rw [eq]; exact fq⟩, ep, eq⟩
  have half : (0 : ℝ≥0∞) < 1 / 2 ∧ (1 : ℝ≥0∞) / 2 < 1 :=
    ⟨by rw [one_div]; exact ENNReal.inv_pos.mpr (by finiteness), by simpa only [one_div] using ENNReal.one_half_lt_one⟩
  refine ⟨C, P, Q, fun _ h => ⟨h.1, h.2.1⟩, ⟨probMix hs, fun _ h => h.2.2.1, ?_⟩,
    ⟨probMix ht, fun _ h => h.2.2.2, ?_⟩, fair, ?_, L, ml, ?_⟩
  · intro A ha _
    obtain ⟨B, h, e, _⟩ := fair A ha
    exact ⟨B, h.2.1, h, e.symm ▸ half⟩
  · intro A ha _
    obtain ⟨B, h, _, e⟩ := fair A ha
    exact ⟨B, h.2.1, h, e.symm ▸ half⟩
  · intro A
    simp [P, Q, mix, hu, hv]
  · simp only [P, Q, valMix _ _ ml, inter_self, sep.inter_eq, measure_empty,
      vl, mul_one, mul_zero, add_zero]
    exact ne_of_lt (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 2 / 3) |>.mpr
      (by norm_num : (1 : ℝ) / 3 < 2 / 3))
