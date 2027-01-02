import OMAStatements.S_mo_371845_c2

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace OMA.S_mo_371845_c2
variable {d : ℕ}

local instance prob (ρ : P2 d) : IsProbabilityMeasure ρ.val := ρ.property.1

private lemma sc : Continuous sigmoid := by
  unfold sigmoid
  exact Continuous.inv₀ (by fun_prop) (by intro t; positivity)

private lemma sb (t : ℝ) : ‖sigmoid t‖ ≤ 1 := by
  unfold sigmoid
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact inv_le_one_of_one_le₀ (by simp [Real.exp_nonneg])

private lemma rc (ρ : P2 d) : Continuous (response ρ) := by
  unfold response
  refine continuous_of_dominated (bound := fun _ => 1) ?_ ?_ (integrable_const _) ?_
  · intro x
    exact (sc.comp (by fun_prop : Continuous fun w : Weights d => ⟪w, x.2⟫ - x.1)).aestronglyMeasurable
  · exact fun x => ae_of_all _ fun w => sb _
  · exact ae_of_all _ fun w => sc.comp (by fun_prop : Continuous fun x : Input d => ⟪w, x.2⟫ - x.1)

private lemma rb (ρ : P2 d) (x : Input d) : ‖response ρ x‖ ≤ 1 := by
  unfold response
  simpa using norm_integral_le_of_norm_le_const (μ := ρ.val) (C := 1)
    (f := fun w => sigmoid (⟪w, x.2⟫ - x.1)) (ae_of_all _ fun w => sb _)

private lemma splitAug (ρ : P2 d) :
    augmented ρ = fun x => response ρ x + moment ρ := by
  funext x
  have hm : MemLp id (↑(2 : ℕ)) ρ.val := by simpa using ρ.property.2
  unfold augmented response moment
  refine integral_add ?_ (hm.integrable_norm_pow (by decide))
  exact (integrable_const (1 : ℝ)).mono'
    (sc.comp (by fun_prop : Continuous fun w : Weights d => ⟪w, x.2⟫ - x.1)).aestronglyMeasurable
    (ae_of_all _ fun w => sb _)

private lemma sharp (a : ℝ) :
    Tendsto (fun n : ℕ => sigmoid ((n : ℝ) * (n * a + 1))) atTop
      (𝓝 (if 0 ≤ a then 1 else 0)) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  split_ifs with ha
  · have ht : Tendsto (fun n : ℕ => (n : ℝ) * (n * a + 1)) atTop atTop := by
      apply tendsto_atTop_mono _ hn
      intro n
      nlinarith [mul_nonneg (sq_nonneg (n : ℝ)) ha]
    have he := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)
    simpa [sigmoid, Function.comp_def] using
      ((tendsto_const_nhds (x := (1 : ℝ))).add he).inv₀ (by norm_num)
  · have ht : Tendsto (fun n : ℕ => -((n : ℝ) * (n * a + 1))) atTop atTop := by
      apply tendsto_atTop_mono' _ _ hn
      filter_upwards [(hn.atTop_mul_const (neg_pos.mpr (lt_of_not_ge ha))).eventually
        (eventually_ge_atTop 2)] with n h
      nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)]
    exact tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_left _ 1 (Real.tendsto_exp_atTop.comp ht))

private noncomputable def probe (v : Weights d) (t : ℝ) (n : ℕ) : Input d :=
  (-((n : ℝ) * (n * t + 1)), (-((n : ℝ)^2)) • v)

private lemma cdf (ρ : P2 d) (v : Weights d) (t : ℝ) :
    Tendsto (fun n => response ρ (probe v t n)) atTop
      (𝓝 ((ρ.val.map (fun w => ⟪w, v⟫)).real (Set.Iic t))) := by
  have hp : Measurable (fun w : Weights d => ⟪w, v⟫) := by fun_prop
  rw [measureReal_def, Measure.map_apply hp measurableSet_Iic, ← measureReal_def,
    ← integral_indicator_one (measurableSet_Iic.preimage hp)]
  unfold response
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) ?_ (integrable_const _)
    (fun n => ae_of_all _ fun w => sb _) ?_
  · intro n
    exact (sc.comp (by fun_prop : Continuous fun w : Weights d =>
      ⟪w, (probe v t n).2⟫ - (probe v t n).1)).aestronglyMeasurable
  · refine ae_of_all _ fun w => ?_
    simp only [probe, real_inner_smul_right, Set.indicator, Set.mem_preimage, Set.mem_Iic,
      Pi.one_apply]
    convert sharp (t - ⟪w, v⟫) using 2
    · congr 1
      ring
    · simp [sub_nonneg]

private lemma inj : Function.Injective (response (d := d)) := by
  intro ρ τ h
  apply Subtype.ext
  apply Measure.ext_of_charFun
  funext v
  let p := fun w : Weights d => ⟪w, v⟫
  have hp : Measurable p := by unfold p; fun_prop
  have he : ρ.val.map p = τ.val.map p := by
    apply Measure.ext_of_Iic
    intro t
    apply ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _) |>.mp
    have hh := cdf ρ v t
    rw [h] at hh
    exact tendsto_nhds_unique hh (cdf τ v t)
  let f := fun y : ℝ => Complex.exp (y * Complex.I)
  have hf : Continuous f := by unfold f; fun_prop
  have hi := congrArg (fun m : Measure ℝ => ∫ y, f y ∂m) he
  rw [integral_map hp.aemeasurable hf.aestronglyMeasurable,
      integral_map hp.aemeasurable hf.aestronglyMeasurable] at hi
  exact hi
end OMA.S_mo_371845_c2

open OMA.S_mo_371845_c2

theorem OMA.solution : type_of% @OMA.S_mo_371845_c2.main := by
  intro d hd ν hν hopen
  let : IsProbabilityMeasure ν := hν
  let : ν.IsOpenPosMeasure := hopen
  have h (ρ : P2 d) : MemLp (response ρ) 2 ν :=
    MemLp.of_bound (rc ρ).aestronglyMeasurable 1 (ae_of_all _ (rb ρ))
  have k (ρ : P2 d) : MemLp (augmented ρ) 2 ν := by
    rw [splitAug]
    exact (h ρ).add (memLp_const _)
  refine ⟨h, k, ?_, ?_, ?_, ?_⟩
  · intro ρ τ he
    apply inj
    apply (Continuous.ae_eq_iff_eq ν (rc ρ) (rc τ)).mp
    exact ((h ρ).coeFn_toLp).symm.trans
      ((Filter.EventuallyEq.of_eq (congrArg (fun z : Lp ℝ 2 ν => ⇑z) he)).trans (h τ).coeFn_toLp)
  · intro hb
    obtain ⟨C, hc⟩ := hb 1
    let v : Weights d := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
    have hv : ‖v‖ = 1 := by simp [v]
    let w := (|C| + 1) • v
    have hw : MemLp id 2 (Measure.dirac w) := by
      apply MemLp.of_bound (by fun_prop) ‖w‖
      simp [ae_dirac_eq]
    let ρ : P2 d := ⟨Measure.dirac w, inferInstance, hw⟩
    have hl : ‖(h ρ).toLp (response ρ)‖ ≤ ‖Lp.const 2 ν (1 : ℝ)‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [(h ρ).coeFn_toLp, Lp.coeFn_const 2 ν (1 : ℝ)] with x hx hy
      simpa [hx, hy] using rb ρ x
    have hC := hc ρ (by simpa [Lp.norm_const 2 ν (1 : ℝ) (by norm_num)] using hl)
    simp [moment, ρ, w, norm_smul, hv, abs_of_pos (show 0 < |C| + 1 by positivity)] at hC
    nlinarith [le_abs_self C, abs_nonneg C]
  · intro ρ τ he
    have ac (μ : P2 d) : Continuous (augmented μ) := by
      rw [splitAug]
      exact (rc μ).add continuous_const
    have e := (Continuous.ae_eq_iff_eq ν (ac ρ) (ac τ)).mp
      (((k ρ).coeFn_toLp).symm.trans
      ((Filter.EventuallyEq.of_eq (congrArg (fun z : Lp ℝ 2 ν => ⇑z) he)).trans (k τ).coeFn_toLp))
    rw [splitAug, splitAug] at e
    have e0 : moment ρ = moment τ := by
      let : IsProbabilityMeasure ρ.val := ρ.property.1
      let : IsProbabilityMeasure τ.val := τ.property.1
      simpa [response] using congrFun e (0, 0)
    apply inj
    funext x
    simpa [e0] using congrFun e x
  · intro R
    refine ⟨R, fun ρ hr => ?_⟩
    have hm : 0 ≤ moment ρ := integral_nonneg fun w => sq_nonneg _
    have hl : ‖Lp.const 2 ν (moment ρ)‖ ≤ ‖(k ρ).toLp (augmented ρ)‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [Lp.coeFn_const 2 ν (moment ρ), (k ρ).coeFn_toLp] with x hx hy
      rw [hx, hy, splitAug]
      have hp : 0 ≤ response ρ x := by
        unfold response sigmoid
        exact integral_nonneg fun w => by positivity
      simp [Real.norm_eq_abs, abs_of_nonneg hm, abs_of_nonneg (add_nonneg hp hm), hp]
    simpa [Lp.norm_const 2 ν (moment ρ) (by norm_num), Real.norm_eq_abs,
      abs_of_nonneg hm] using hl.trans hr
