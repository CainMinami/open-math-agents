import OMAStatements.S_mo_125564_c2
open MeasureTheory Set Filter Topology
open scoped Real
open OMA.S_mo_125564_c2
variable {n : ℕ}

lemma pole (w : ℝ → ℝ) (hw : ContinuousAt w 0) (hp : 0 < w 0)
    (hi : Integrable (fun t => w t / |Real.sin t|) (volume.restrict (Ioo (-π) π))) : False := by
  obtain ⟨ε, he, hb⟩ := Metric.eventually_nhds_iff.mp
    (hw.eventually (lt_mem_nhds (show w 0 / 2 < w 0 by linarith)))
  have hd : 0 < min ε π := lt_min he Real.pi_pos
  have hs : Ioo 0 (min ε π) ⊆ Ioo (-π) π :=
    Ioo_subset_Ioo (by linarith [Real.pi_pos]) (min_le_right _ _)
  have hh := (hi.mono_measure (Measure.restrict_mono hs le_rfl)).div_const (w 0 / 2)
  have bad : IntegrableOn (fun t : ℝ => t ^ (-1 : ℝ)) (Ioo 0 (min ε π)) := by
    apply hh.mono' (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht0 := ht.1
    obtain ⟨hte, htp⟩ := lt_min_iff.mp ht.2
    have hwt : w 0 / 2 < w t := hb (y := t) (by simpa [Real.dist_eq, abs_of_pos ht0] using hte)
    have hsin := Real.sin_pos_of_pos_of_lt_pi ht0 htp
    have hle : |Real.sin t| ≤ t := Real.abs_sin_le_abs.trans_eq (abs_of_pos ht0)
    simp only [Real.rpow_neg_one, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht0)]
    rw [le_div_iff₀ (by linarith : 0 < w 0 / 2), inv_mul_eq_div]
    exact div_le_div₀ (by linarith) hwt.le (abs_pos.mpr hsin.ne') hle
  exact (lt_irrefl _) ((intervalIntegral.integrableOn_Ioo_rpow_iff hd).mp bad)

lemma contAngles : Continuous (fun p : ℝ × (Fin n → ℝ) => angles p.1 p.2) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases <;> simp [angles] <;> fun_prop

lemma contVand : Continuous (vand (n := n)) := by
  unfold vand
  fun_prop

lemma contRest : Continuous (fun p : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ) => rest p.1 p.2) := by
  unfold rest
  fun_prop

lemma witness (n : ℕ) : ∃ a : Fin n → ℝ,
    a ∈ Set.pi univ (fun _ => Ioo (-π) π) ∧
    vand (angles 0 a) ≠ 0 ∧ rest (angles 0 a) (angles 0 a) ≠ 0 := by
  let d := π / (2 * ((n : ℝ) + 1))
  have hd : 0 < d := by unfold d; positivity
  let a : Fin n → ℝ := fun i => (i.succ.val : ℝ) * d
  let u := angles 0 a
  have hu (i : Fin (n+1)) : u i = (i.val : ℝ) * d := by
    cases i using Fin.cases <;> simp [u, angles, a]
  have hm : StrictMono u := by
    intro i j hij
    rw [hu, hu]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast Fin.lt_def.mp hij) hd
  have h0 : u 0 = 0 := by simp [hu]
  have hl (i) : 0 ≤ u i := h0 ▸ hm.monotone (Fin.zero_le i)
  have hr (i) : u i < π / 2 := by
    rw [hu]
    calc
      _ < ((n : ℝ) + 1) * d := mul_lt_mul_of_pos_right (by exact_mod_cast i.isLt) hd
      _ = π / 2 := by unfold d; field_simp
  refine ⟨a, ?_, ?_, ?_⟩
  · intro i _
    change -π < a i ∧ a i < π
    have he : u i.succ = a i := by simp [u, angles]
    rw [← he]
    constructor <;> linarith [hl i.succ, hr i.succ, Real.pi_pos]
  · apply Finset.prod_ne_zero_iff.mpr
    rintro ⟨i,j⟩ hij
    have h : i < j := (Finset.mem_filter.mp hij).2
    exact mul_ne_zero two_ne_zero (Real.sin_pos_of_pos_of_lt_pi
      (sub_pos.mpr (hm h)) (by change u j - u i < π; linarith [hr j, hl i, Real.pi_pos])).ne'
  · refine mul_ne_zero two_ne_zero (Finset.prod_ne_zero_iff.mpr ?_)
    rintro ⟨i,j⟩ hij
    have h : (i,j) ≠ (0,0) := (Finset.mem_erase.mp hij).1
    have hp : 0 < u i + u j := by
      by_cases hi : i = 0
      · have hj : j ≠ 0 := fun e => h (Prod.ext hi e)
        linarith [hl i, hm (lt_of_le_of_ne (Fin.zero_le j) (Ne.symm hj))]
      · linarith [hl j, hm (lt_of_le_of_ne (Fin.zero_le i) (Ne.symm hi))]
    exact mul_ne_zero two_ne_zero (Real.sin_pos_of_pos_of_lt_pi hp (by linarith [hr i, hr j])).ne'

def good (n : ℕ) : Set (Base n) :=
  {z : Base n | vand (angles 0 z.2.1) ≠ 0 ∧ vand (angles 0 z.2.2) ≠ 0 ∧
    rest (angles 0 z.2.1) (angles 0 z.2.2) ≠ 0}

lemma good_open (n : ℕ) : IsOpen (good n) := by
  have ca : Continuous (fun z : Base n => angles 0 z.2.1) :=
    (contAngles (n := n)).comp (continuous_const.prodMk continuous_snd.fst)
  have cb : Continuous (fun z : Base n => angles 0 z.2.2) :=
    (contAngles (n := n)).comp (continuous_const.prodMk continuous_snd.snd)
  have a : Continuous (fun z : Base n => vand (angles 0 z.2.1)) := contVand.comp ca
  have b : Continuous (fun z : Base n => vand (angles 0 z.2.2)) := contVand.comp cb
  have r : Continuous (fun z : Base n => rest (angles 0 z.2.1) (angles 0 z.2.2)) :=
    by simpa only [Function.comp_def] using (contRest (n := n)).comp (ca.prodMk cb)
  have zero : Continuous (fun _ : Base n => (0 : ℝ)) := continuous_const
  exact (isOpen_ne_fun a zero).inter ((isOpen_ne_fun b zero).inter (isOpen_ne_fun r zero))

lemma good_pos (n : ℕ) : volume (box n ∩ good n) ≠ 0 := by
  have op : IsOpen (Set.pi (univ : Set (Fin n)) (fun _ => Ioo (-π) π)) :=
    isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)
  have ob : IsOpen (box n) := isOpen_Ioo.prod (op.prod op)
  obtain ⟨a,ha,hv,hr⟩ := witness n
  exact ((ob.inter (good_open n)).measure_pos volume
    ⟨(0,a,a), ⟨⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩,ha,ha⟩,hv,hv,hr⟩).ne'

lemma slice_bad (c : ℝ) (hc : 0 < c) (z : Base n) (hz : z ∈ good n)
    (hzint : Integrable (fun t => density c (z,t)) (volume.restrict (Ioo (-π) π))) : False := by
  obtain ⟨h1,h2,h3⟩ := hz
  have ct : Continuous (fun t : ℝ => angles t z.2.1) :=
    contAngles.comp (continuous_id.prodMk continuous_const)
  refine pole (fun t => c * weight z t) ?_ ?_ hzint
  · exact continuousAt_const.mul ((((contVand.comp ct).continuousAt.mul continuousAt_const).div
      (contRest.comp (ct.prodMk (continuous_const (y := angles 0 z.2.2)))).continuousAt h3).abs)
  · exact mul_pos hc (abs_pos.mpr (div_ne_zero (mul_ne_zero h1 h2) h3))

lemma diverges (c : ℝ) (hc : 0 < c)
    (hi : Integrable (density (n := n) c)
      ((volume.restrict (box n)).prod (volume.restrict (Ioo (-π) π)))) : False := by
  have h : ∀ᵐ z ∂(volume.restrict (box n ∩ good n)),
      Integrable (fun t => density c (z,t)) (volume.restrict (Ioo (-π) π)) :=
    hi.prod_right_ae.filter_mono (ae_mono (Measure.restrict_mono inter_subset_left le_rfl))
  obtain ⟨z,hz,hi'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (good_pos n) h
  exact slice_bad c hc z hz.2 hi'

set_option maxHeartbeats 500000 in
lemma density_meas (c : ℝ) : Measurable (density (n := n) c) := by
  have ca : Continuous (fun p : Base n × ℝ => angles p.2 p.1.2.1) :=
    (contAngles (n := n)).comp (continuous_snd.prodMk continuous_fst.snd.fst)
  have cb : Continuous (fun p : Base n × ℝ => angles 0 p.1.2.2) :=
    (contAngles (n := n)).comp (continuous_const.prodMk continuous_fst.snd.snd)
  exact (measurable_const.mul (((contVand.comp ca).measurable.mul
    (contVand.comp cb).measurable).div (contRest.comp (ca.prodMk cb)).measurable).abs).div
      (Real.continuous_sin.comp continuous_snd).measurable.abs

theorem OMA.solution : type_of% @OMA.S_mo_125564_c2.main := by
  intro n H _ m _ _ read hread c hc heq
  apply diverges (n := n) c hc
  refine ⟨(density_meas c).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun p => by
    unfold density weight
    positivity))]
  have h := congrArg (fun μ : Measure (Base n × ℝ) => μ univ) heq
  simp only [Measure.map_apply hread MeasurableSet.univ, preimage_univ, measure_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  rw [← h]
  exact ENNReal.one_lt_top
