import OMAStatements.S_mo_240347_c2

open MeasureTheory Set Filter Topology
open scoped NNReal
open OMA.S_mo_240347_c2

namespace Passage

variable {P : ℝ → Measure Path} {r : ℝ}

private lemma finiteClock (hr : 0 < r) : IsFiniteMeasure (clock r) := by
  apply isFiniteMeasure_withDensity
  have h : Integrable (fun t : ℝ => r * Real.exp (-r * t))
      (volume.restrict (Ioi 0)) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) 0).integrable.const_mul r
  rw [← ofReal_integral_eq_lintegral_ofReal h
    (Eventually.of_forall fun t => mul_nonneg hr.le (Real.exp_pos _).le)]
  exact ENNReal.ofReal_ne_top

private def obs (f : ℝ → ℝ) (z : Sample) := f (z.1 z.2.toNNReal)

private lemma obs_meas {f : ℝ → ℝ} (hf : Measurable f) : Measurable (obs f) := by
  apply hf.comp
  exact (show Continuous (fun z : Sample => z.1 z.2.toNNReal) by fun_prop).measurable

private lemma unchanged {y : ℝ} {z : Sample} (hz : z ∈ hit y) (f : ℝ → ℝ) :
    obs f (restart y z) = obs f z := by
  obtain ⟨t, ht, he⟩ := hz
  have hτ : sInf {u : ℝ≥0 | z.1 u = y} ≤ z.2.toNNReal :=
    (csInf_le ⟨0, fun _ _ => zero_le⟩ (show t ∈ {u : ℝ≥0 | z.1 u = y} from he)).trans ht.2
  simp only [obs, restart, ContinuousMap.coe_mk, Real.toNNReal_coe, add_tsub_cancel_of_le hτ]

private lemma clock_eq (hr : 0 < r) (x : ℝ) [IsProbabilityMeasure (P x)]
    (f : ℝ → ℝ) (hf : Measurable f) (B : ℝ) (hb : ∀ u, ‖f u‖ ≤ B) :
    ∫ z, obs f z ∂law P r x = r * value P r f x := by
  have := finiteClock hr
  have hi : Integrable (obs f) ((P x).prod (clock r)) :=
    (integrable_const B).mono' (obs_meas hf).aestronglyMeasurable
      (Eventually.of_forall fun z => hb _)
  unfold law value
  rw [integral_prod _ hi, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ω
  unfold clock
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [ENNReal.toReal_ofReal (mul_nonneg hr.le (Real.exp_pos _).le), smul_eq_mul, mul_assoc]
  rfl

private lemma stable {x a : ℝ} {s : Set ℝ} (hs : uIcc a x ∈ 𝓝[s] x)
    (z : Sample) (hz : z.1 0 = a) :
    ∀ᶠ y in 𝓝[s] x, z ∈ hit y ↔ z ∈ hit x := by
  by_cases hx : z ∈ hit x
  · filter_upwards [hs] with y hy
    refine iff_of_true ?_ hx
    obtain ⟨t, ht, he⟩ := hx
    rw [← hz, ← he] at hy
    obtain ⟨u, hu, eq⟩ := intermediate_value_uIcc
      (a := 0) (b := t) z.1.continuous.continuousOn hy
    rw [uIcc_of_le ht.1] at hu
    exact ⟨u, ⟨hu.1, hu.2.trans ht.2⟩, eq⟩
  · have hc : IsClosed (z.1 '' Icc 0 z.2.toNNReal) :=
      (isCompact_Icc.image z.1.continuous).isClosed
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hc.isOpen_compl.mem_nhds hx)] with y hy
    exact iff_of_false hy hx

private lemma hit_integral {x a : ℝ} {s : Set ℝ} (hs : uIcc a x ∈ 𝓝[s] x)
    (M : Measure Sample) [IsFiniteMeasure M] (ha : ∀ᵐ z ∂M, z.1 0 = a)
    (hm : ∀ y, MeasurableSet (hit y))
    (g : Sample → ℝ) (hg : Measurable g) (B : ℝ) (hb : ∀ z, ‖g z‖ ≤ B) :
    ContinuousWithinAt (fun y => ∫ z, (hit y).indicator g z ∂M) s x := by
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun y => (hit y).indicator g) (f := (hit x).indicator g) (fun _ => |B|)
    (Eventually.of_forall fun y => (hg.indicator (hm y)).aestronglyMeasurable)
    ?_ (integrable_const _) ?_
  · refine Eventually.of_forall fun y => Eventually.of_forall fun z => ?_
    by_cases hz : z ∈ hit y
    · rw [indicator_of_mem hz]
      exact (hb z).trans (le_abs_self _)
    · simp [hz]
  · filter_upwards [ha] with z hz
    apply tendsto_const_nhds.congr'
    filter_upwards [stable hs z hz] with y hy
    by_cases hx : z ∈ hit x
    · rw [indicator_of_mem hx, indicator_of_mem (hy.mpr hx)]
    · rw [indicator_of_notMem hx, indicator_of_notMem (mt hy.mp hx)]

private lemma side {x a : ℝ} {s : Set ℝ} (hs : uIcc a x ∈ 𝓝[s] x)
    (hp : ∀ u, IsProbabilityMeasure (P u)) (ha : ∀ᵐ ω ∂P a, ω 0 = a)
    (hm : RegularMarkov P) (hr : 0 < r) (f : ℝ → ℝ) (hf : Regular f) :
    ContinuousWithinAt (value P r f) s x := by
  have := finiteClock hr
  let M := law P r a
  have : IsFiniteMeasure M := by
    unfold M law
    infer_instance
  have hstart : ∀ᵐ z ∂M, z.1 0 = a :=
    (Measure.quasiMeasurePreserving_fst (ν := clock r)).ae ha
  have hmeas : ∀ y, MeasurableSet (hit y) := fun y => (hm r hr a y).1
  obtain ⟨l, u, hlu⟩ := hf.2.1
  have hb : ∀ t, ‖f t‖ ≤ max (-l) u := by
    intro t
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(hlu t).1, le_max_left (-l) u], (hlu t).2.trans (le_max_right _ _)⟩
  let N := fun y => ∫ z, (hit y).indicator (obs f) z ∂M
  let D := fun y => ∫ z, (hit y).indicator (1 : Sample → ℝ) z ∂M
  have hn : ContinuousWithinAt N s x :=
    hit_integral hs M hstart hmeas _ (obs_meas hf.1) _ (fun z => hb _)
  have hd : ContinuousWithinAt D s x :=
    hit_integral hs M hstart hmeas _ measurable_const 1 (by intro z; simp)
  have pos : ∀ y, D y ≠ 0 := by
    intro y
    unfold D
    rw [integral_indicator_one (hmeas y), Measure.real_def]
    exact (ENNReal.toReal_pos (hm r hr a y).2.1.ne' (measure_ne_top M _)).ne'
  have eq : value P r f = N / (D * fun _ => r) := by
    funext y
    change value P r f y = N y / (D y * r)
    apply (eq_div_iff (mul_ne_zero (pos y) hr.ne')).2
    obtain ⟨hy, _, hrest, hmap⟩ := hm r hr a y
    have hN : N y = (M (hit y)).toReal * (r * value P r f y) := by
      unfold N
      rw [integral_indicator hy]
      calc
        _ = ∫ z in hit y, obs f (restart y z) ∂M := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem hy] with z hz
          exact (unchanged hz f).symm
        _ = ∫ z, obs f z ∂((M.restrict (hit y)).map (restart y)) :=
          (integral_map hrest (obs_meas hf.1).aestronglyMeasurable).symm
        _ = _ := by
          unfold M
          rw [hmap, integral_smul_measure, clock_eq hr y f hf.1 _ hb, smul_eq_mul]
    rw [hN]
    unfold D
    rw [integral_indicator_one hy, Measure.real_def]
    ring
  rw [eq]
  exact hn.div (hd.mul continuousWithinAt_const) (mul_ne_zero (pos x) hr.ne')

end Passage

theorem OMA.solution : type_of% @OMA.S_mo_240347_c2.main := by
  intro μ σ f P r _ _ hf _ hP _ hm hr
  apply continuous_iff_continuousAt.mpr
  intro x
  apply continuousAt_iff_continuous_left_right.mpr
  constructor
  · apply Passage.side (a := x - 1) _ (fun u => (hP u).1) (hP _).2.1 hm hr f hf
    rw [uIcc_of_le (by linarith : x - 1 ≤ x)]
    exact Icc_mem_nhdsLE (by linarith)
  · apply Passage.side (a := x + 1) _ (fun u => (hP u).1) (hP _).2.1 hm hr f hf
    rw [uIcc_of_ge (by linarith : x ≤ x + 1)]
    exact Icc_mem_nhdsGE (by linarith)
