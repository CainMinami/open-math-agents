import OMAStatements.S_mo_356564_c2

open MeasureTheory OMA.S_mo_356564_c2
open scoped ENNReal

variable {E T : Type} [MeasurableSpace E] {μ : Measure E}

private lemma entry_eq {q w : E → ℝ≥0∞} (hq : Measurable q)
    (hfin : ∀ y, q y ≠ ⊤) (hw : Measurable w) :
    entry μ q w = ∫⁻ y, w y ∂μ := by
  change (∫⁻ y, (w / q) y ∂μ.withDensity q) + _ = _
  rw [lintegral_withDensity_eq_lintegral_mul μ hq (hw.div hq),
    ← lintegral_add_left (hq.mul (hw.div hq))]
  apply lintegral_congr
  intro y
  simp only [Pi.mul_apply, Pi.div_apply]
  by_cases h : q y = 0
  · simp [h]
  · simp [h, ENNReal.mul_div_cancel h (hfin y)]

private lemma table_sum [Fintype T] {L : E → T}
    (hL : ∀ t, MeasurableSet {y | L y = t})
    {q w : E → ℝ≥0∞} (hq : Measurable q) (hfin : ∀ y, q y ≠ ⊤)
    (hw : Measurable w) (b : T → ℝ≥0∞) :
    (∑ t, b t * entry μ q (cell L t w)) = ∫⁻ y, b (L y) * w y ∂μ := by
  have hm : ∀ t, Measurable (cell L t w) := fun t => hw.indicator (hL t)
  calc
    _ = ∑ t, ∫⁻ y, b t * cell L t w y ∂μ := by
      apply Finset.sum_congr rfl
      intro t _
      rw [entry_eq hq hfin (hm t), lintegral_const_mul _ (hm t)]
    _ = ∫⁻ y, ∑ t, b t * cell L t w y ∂μ :=
      (lintegral_finsetSum Finset.univ (f := fun t y => b t * cell L t w y)
        (fun t _ => measurable_const.mul (hm t))).symm
    _ = _ := by
      apply lintegral_congr
      intro y
      rw [Finset.sum_eq_single (L y)]
      · simp [cell]
      · intro t _ ht
        simp [cell, Ne.symm ht]
      · simp

private lemma pick_spec {I : Finset ℕ} (h : I.Nonempty) (s : ↥I → ℝ≥0∞) :
    (∀ i, s (pick h s) ≤ s i) ∧ (∀ i, s i = s (pick h s) → pick h s ≤ i) := by
  unfold pick
  dsimp only
  have hu : (Finset.univ : Finset ↥I).Nonempty := by
    obtain ⟨i, hi⟩ := h
    exact ⟨⟨i, hi⟩, Finset.mem_univ _⟩
  let F := Finset.univ.filter fun i => s i = Finset.univ.inf' hu s
  have hf : F.Nonempty := by
    obtain ⟨i, hi, e⟩ := Finset.exists_mem_eq_inf' hu s
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, e.symm⟩⟩
  have he := (Finset.mem_filter.mp (F.min'_mem hf)).2
  constructor
  · intro i
    exact he.le.trans (Finset.inf'_le s (Finset.mem_univ i))
  · intro i hi
    exact F.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.trans he⟩)

theorem OMA.solution : type_of% @OMA.S_mo_356564_c2.main := by
  intro I hI E mE μ hμ p hp hp0 hpi hc r hr hr0 hn x k T ft L hL q A B
  have hrm (i : ↥I) : Measurable (fun y => r ((i,x),y)) :=
    hr.comp (measurable_const.prodMk measurable_id)
  have hq : Measurable q := (hrm k).ennreal_ofReal
  have hf : ∀ y, q y ≠ ⊤ := fun _ => ENNReal.ofReal_ne_top
  constructor
  · constructor
    have hint : Integrable (fun y => r ((k,x),y)) μ := by
      by_contra h
      exact one_ne_zero ((hn k x).symm.trans (integral_undef h))
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    unfold q
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun y => hr0 ((k,x),y)), hn, ENNReal.ofReal_one]
  intro a ha g s σ j
  have hgi : Integrable g μ := by
    have e : g = fun y => ∑ t, {z | L z = t}.indicator (fun z => p z * a t) y := by
      funext y
      rw [Finset.sum_eq_single (L y)]
      · simp [g]
      · intro t _ ht
        simp [Ne.symm ht]
      · simp
    rw [e]
    exact integrable_finsetSum _ fun t _ => (hpi.mul_const _).indicator (hL t)
  have mass : (∑ t, ENNReal.ofReal (a t) * A t).toReal = ∫ y, g y ∂μ := by
    unfold A
    rw [table_sum hL hq hf hp.ennreal_ofReal,
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall
        fun y => mul_nonneg (hp0 y).le (ha (L y))) hgi.aestronglyMeasurable]
    congr 1
    apply lintegral_congr
    intro y
    simp [ENNReal.ofReal_mul (hp0 y).le, mul_comm]
  have eq : ∀ i, s i = σ i := by
    intro i
    have hw : Measurable (fun y => ENNReal.ofReal (p y ^ 2) *
        (ENNReal.ofReal (r ((i,x),y)))⁻¹) :=
      (hp.pow_const 2).ennreal_ofReal.mul (hrm i).ennreal_ofReal.inv
    unfold s cost B σ sigma
    dsimp only
    rw [mass, table_sum hL hq hf hw]
    apply lintegral_congr
    intro y
    have e : (g y - p y / (∫ z, p z ∂μ) * (∫ z, g z ∂μ)) ^ 2 =
        (a (L y) - (∫ z, g z ∂μ) / (∫ z, p z ∂μ)) ^ 2 * p y ^ 2 := by
      unfold g
      simp only [div_eq_mul_inv]
      ring
    rw [e, ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
  refine ⟨eq, ?_⟩
  rw [← funext eq]
  exact pick_spec hI s
