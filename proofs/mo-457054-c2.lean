import OMAStatements.S_mo_457054_c2

open MeasureTheory Filter Topology OMA.S_mo_457054_c2
noncomputable section
namespace Counter

private def probe (x : ℝ) := (1 + |x|)⁻¹

private lemma obstruction {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : ℝ → ℝ → Ω → ℝ) (t : ℝ)
    (hm : ∀ x, Measurable (X x t)) (hb : BoundedAt μ X t) :
    ∃ f : ℝ → ℝ, Continuous f ∧ Tendsto f (cocompact ℝ) (𝓝 0) ∧
      ¬ Tendsto (P μ X t f) (cocompact ℝ) (𝓝 0) := by
  obtain ⟨R, hR, h⟩ := hb
  have hc : Continuous probe := by
    unfold probe
    exact (continuous_const.add continuous_abs).inv₀ (by intro x; exact (show (0 : ℝ) < 1 + |x| by positivity).ne')
  refine ⟨probe, hc, ?_, ?_⟩
  · exact tendsto_inv_atTop_zero.comp
      (show Tendsto (fun x : ℝ => 1 + |x|) (cocompact ℝ) atTop from
        tendsto_atTop_mono (fun x => by rw [Real.norm_eq_abs]; linarith)
          tendsto_norm_cocompact_atTop)
  have hp (x) : 0 < probe x := by unfold probe; positivity
  have hi (Y : Ω → ℝ) (hy : Measurable Y) : Integrable (fun w => probe (Y w)) μ := by
    refine (integrable_const (1 : ℝ)).mono' (hc.measurable.comp hy).aestronglyMeasurable
      (Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (hp _)]
    exact inv_le_one_of_one_le₀ (by simp)
  have hpos : 0 < ∫ w, probe (R w) ∂μ := by
    apply (integral_pos_iff_support_of_nonneg (fun w => (hp _).le) (hi R hR)).2
    have hs : Function.support (fun w => probe (R w)) = Set.univ :=
      Set.eq_univ_of_forall fun w => (hp _).ne'
    simp [hs]
  intro ht
  apply hpos.not_ge
  refine ge_of_tendsto ht (Eventually.of_forall fun x => ?_)
  refine integral_mono_ae (hi R hR) (hi _ (hm x)) ?_
  filter_upwards [h] with w hw
  exact (inv_anti₀ (by positivity : (0:ℝ) < 1 + |X x t w|)
    (add_le_add_right ((hw x).trans (le_abs_self _)) 1))

/- The negative half-line flows towards zero. The nonnegative half-line
flows towards one, including the trajectory started at zero. -/
private def c (x : ℝ) : ℝ := if x < 0 then 0 else 1
private def F (x t : ℝ) := c x + (x - c x) / (1 + t * |x - c x|)
private def b (x : ℝ) := -(x - c x) * |x - c x|

private lemma cm : Measurable c :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const

private lemma den (x : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 < 1 + t * |x - c x| := by
  positivity

private lemma negF {x t : ℝ} (hx : x < 0) (ht : 0 ≤ t) : F x t < 0 := by
  simp only [F, c, if_pos hx, sub_zero, zero_add]
  exact div_neg_of_neg_of_pos hx (by positivity)

private lemma center (x : ℝ) {t : ℝ} (ht : 0 ≤ t) : c (F x t) = c x := by
  by_cases hx : x < 0
  · simp [c, hx, negF hx ht]
  have hn : 0 ≤ F x t := by
    simp only [F, c, if_neg hx]
    rw [add_comm, ← neg_le_iff_add_nonneg, le_div_iff₀ (by positivity : 0 < 1 + t * |x - 1|)]
    nlinarith [mul_nonneg ht (abs_nonneg (x - 1))]
  simp [c, hx, hn.not_gt]

private lemma shift (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    F x t - c (F x t) = (x - c x) / (1 + t * |x - c x|) := by
  rw [center x ht, F, add_sub_cancel_left]

private lemma flow (x : ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    F x (s+t) = F (F x s) t := by
  conv_rhs => rw [F]
  rw [shift x hs, center x hs, abs_div, abs_of_pos (den x hs)]
  have h := den x hs
  have h' := den x (add_nonneg hs ht)
  have h'' : 0 < 1 + t * (|x - c x| / (1 + s * |x - c x|)) := by positivity
  unfold F
  congr 1
  field_simp
  ring

private lemma bound (x : ℝ) {t : ℝ} (ht : 0 < t) : |F x t| ≤ 1 + 1 / t := by
  unfold F
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · unfold c; split <;> norm_num
  rw [abs_div, abs_of_pos (den x ht.le), div_le_div_iff₀ (den x ht.le) ht]
  nlinarith

private lemma derivF (x : ℝ) {t : ℝ} (ht : 0 ≤ t) : HasDerivAt (F x) (b (F x t)) t := by
  unfold b
  rw [shift x ht, abs_div, abs_of_pos (den x ht)]
  have hd := ((hasDerivAt_id' t).mul_const |x - c x|).const_add (1 : ℝ)
  convert ((hasDerivAt_const t (x - c x)).div hd (den x ht).ne').const_add (c x) using 1
  <;> first | rfl | (have h := den x ht; field_simp; ring)

private lemma bi (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun u => b (F x u)) volume 0 t := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le ht]
  have h : ContinuousOn (F x) (Set.Icc 0 t) :=
    fun u hu => (derivF x hu.1).continuousAt.continuousWithinAt
  exact ((h.sub continuousOn_const).neg.mul (h.sub continuousOn_const).abs :
    ContinuousOn (fun u => -(F x u - c x) * |F x u - c x|) _).congr
      (fun u hu => by simp [b, center x hu.1])

private def μ : Measure Unit := Measure.dirac ()
private instance : IsProbabilityMeasure μ := by unfold μ; infer_instance
private def X (x t : ℝ) (_ : Unit) := F x t

private lemma evalP (t : ℝ) (f : ℝ → ℝ) (x : ℝ) : P μ X t f x = f (F x t) := by
  simp [P, X]

private lemma init (x : ℝ) : F x 0 = x := by simp [F]

private lemma zeroMart (x : ℝ) (M : ℝ → Unit → ℝ)
    (h : ∀ t, 0 ≤ t → M t = fun _ => 0) : mart μ (X x) M := by
  constructor
  · intro t ht
    rw [h t ht]
    exact ⟨integrable_const _, measurable_const⟩
  · intro s t hs hst A _
    rw [h s hs, h t (hs.trans hst)]

private lemma itoX : Ito μ X := by
  refine ⟨?_, ?_, ?_, b, fun _ => 0, ?_, measurable_const, ?_⟩
  · intro t ht
    have hc := cm.comp (measurable_fst : Measurable (@Prod.fst ℝ Unit))
    change Measurable (fun p : ℝ × Unit => F p.1 t)
    unfold F
    exact hc.add ((measurable_fst.sub hc).div
      (measurable_const.add (measurable_const.mul (measurable_fst.sub hc).abs)))
  · intro x
    exact Eventually.of_forall fun _ => ⟨init x,
      fun t ht => (derivF x ht).continuousAt.continuousWithinAt⟩
  · intro x s t hs ht A _ f _ _
    simp only [evalP, X, flow x hs ht]
  · exact (measurable_id.sub cm).neg.mul (measurable_id.sub cm).abs
  intro x
  have he (t : ℝ) (ht : 0 ≤ t) :
      (∫ u in (0 : ℝ)..t, b (F x u)) = F x t - x := by
    have hd : ∀ u ∈ Set.uIcc 0 t, HasDerivAt (F x) (b (F x u)) u := by
      rw [Set.uIcc_of_le ht]
      exact fun u hu => derivF x hu.1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (bi x ht), init]
  constructor
  · intro t ht
    exact Eventually.of_forall fun _ => ⟨bi x ht, intervalIntegrable_const⟩
  · constructor <;> apply zeroMart <;> intro t ht <;> funext w <;> simp [X, he t ht]

private lemma bad : ¬ Continuous (P μ X 1 (fun y => min 1 (max 0 y))) := by
  intro hc
  have hl := hc.continuousWithinAt (x := 0) (s := Set.Iio 0)
  have hz : Tendsto (P μ X 1 (fun y => min 1 (max 0 y))) (𝓝[<] 0) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [evalP, max_eq_left (negF hx zero_le_one).le, min_eq_right zero_le_one]
  have h := tendsto_nhds_unique hl hz
  rw [evalP] at h
  norm_num [F, c] at h

end Counter

open Counter in
theorem OMA.solution : type_of% @OMA.S_mo_457054_c2.main := by
  constructor
  · intro Ω m ν hν Y hm t ht hb
    exact obstruction ν Y t (fun x => hm x t ht.le) hb
  intro h
  apply bad
  refine (h Unit μ X itoX (fun t ht => ⟨fun _ => 1 + 1 / t, measurable_const,
    Eventually.of_forall fun _ x => bound x ht⟩) 1 zero_le_one
    (fun y => min 1 (max 0 y)) (by fun_prop) ⟨1, ?_⟩).1
  intro y
  exact abs_le.mpr ⟨by simp, min_le_left _ _⟩
