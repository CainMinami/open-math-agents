import OMAStatements.S_mo_322505_c2

open MeasureTheory ProbabilityTheory Filter Finset OMA.S_mo_322505_c2
open scoped Topology

private theorem prior_prob : IsProbabilityMeasure prior := by
  have : IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Ioo]⟩
  unfold prior
  infer_instance

private theorem state_mem (s : Seed) (n : ℕ) : state s n ∈ Set.Ioo (0 : ℝ) 1 := by
  cases n with
  | zero =>
    simp only [state, initial]
    split
    · assumption
    · norm_num [Set.mem_Ioo]
  | succ n =>
    rw [state, move]
    exact ⟨by positivity, (div_lt_one (by positivity)).2
      (lt_add_of_pos_right _ (Real.exp_pos _))⟩

private theorem state_meas (n : ℕ) : Measurable (fun s : Seed => state s n) := by
  induction n with
  | zero =>
    have h : Measurable initial := Measurable.ite measurableSet_Ioo measurable_id measurable_const
    exact h.comp measurable_fst
  | succ n ih =>
    simp only [state, move]
    fun_prop

private theorem weight_meas (x : ℕ → Bool) (n : ℕ) : Measurable (weight x n) := by
  unfold weight
  refine Finset.measurable_prod _ fun i _ => ?_
  have h := state_meas i
  cases x i <;> simp only [likelihood, Bool.false_eq_true, ↓reduceIte] <;> fun_prop

private theorem bounds (x : ℕ → Bool) (n : ℕ) (s : Seed) :
    0 < weight x n s ∧ weight x n s ≤ 1 := by
  have h (k : ℕ) : 0 < likelihood (x k) (state s k) ∧ likelihood (x k) (state s k) ≤ 1 := by
    obtain ⟨hp, hq⟩ := state_mem s k
    cases x k
    · exact ⟨sub_pos.mpr hq, sub_le_self _ hp.le⟩
    · exact ⟨hp, hq.le⟩
  exact ⟨prod_pos fun i _ => (h i).1,
    prod_le_one (fun i _ => (h i).1.le) fun i _ => (h i).2⟩

private theorem online_eq (x : ℕ → Bool) (s : Seed) (n : ℕ) :
    particle x s n = (state s n, weight x n s) := by
  induction n with
  | zero => simp [particle, state, weight]
  | succ n ih =>
    rw [particle, ih]
    simp only [update, weight, prod_range_succ _ (n+1), state]

private theorem averages [IsProbabilityMeasure prior] (f : Seed → ℝ)
    (hm : Measurable f) (hi : Integrable f prior) :
    ∀ᵐ r ∂Measure.infinitePi (fun _ : ℕ => prior),
      Tendsto (fun N : ℕ => (∑ i ∈ range N, f (r i)) / N) atTop (𝓝 (∫ s, f s ∂prior)) := by
  let μ := Measure.infinitePi (fun _ : ℕ => prior)
  let X := fun (i : ℕ) (r : ℕ → Seed) => f (r i)
  have ev (i : ℕ) : MeasurePreserving (fun r : ℕ → Seed => r i) μ prior :=
    ⟨measurable_pi_apply i, Measure.infinitePi_map_eval (fun _ : ℕ => prior) i⟩
  have hx (i : ℕ) : Measurable (X i) := hm.comp (ev i).measurable
  have mapX (i : ℕ) : μ.map (X i) = prior.map f := by
    exact (Measure.map_map hm (ev i).measurable).symm.trans
      (congrArg (fun ν : Measure Seed => ν.map f) (ev i).map_eq)
  have hid (i : ℕ) : IdentDistrib (X i) (X 0) μ μ :=
    ⟨(hx i).aemeasurable, (hx 0).aemeasurable, (mapX i).trans (mapX 0).symm⟩
  have hind : iIndepFun X μ :=
    iIndepFun_infinitePi (P := fun _ : ℕ => prior) (X := fun _ => f) fun _ => hm
  have he : (∫ r, X 0 r ∂μ) = ∫ s, f s ∂prior := by
    exact (integral_map (ev 0).measurable.aemeasurable hm.aestronglyMeasurable).symm.trans
      (congrArg (fun ν : Measure Seed => ∫ s, f s ∂ν) (ev 0).map_eq)
  rw [← he]
  exact strong_law_ae_real X ((ev 0).integrable_comp_of_integrable hi)
    (fun _ _ hij => hind.indepFun hij) hid

theorem OMA.solution : type_of% @OMA.S_mo_322505_c2.main := by
  have := prior_prob
  refine ⟨prior_prob, fun x => ?_⟩
  have wi (n : ℕ) : Integrable (weight x n) prior := by
    refine (integrable_const (1 : ℝ)).mono' (weight_meas x n).aestronglyMeasurable
      (ae_of_all _ fun s => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (bounds x n s).1]
    exact (bounds x n s).2
  have pos (n : ℕ) : 0 < ∫ s, weight x n s ∂prior := by
    apply (integral_pos_iff_support_of_nonneg (fun s => (bounds x n s).1.le) (wi n)).2
    have hs : Function.support (weight x n) = Set.univ :=
      Set.eq_univ_of_forall fun s => (bounds x n s).1.ne'
    rw [hs, measure_univ]
    exact zero_lt_one
  refine ⟨pos, fun s n => ⟨online_eq x s n, ?_⟩, fun A hA => ?_⟩
  · rw [online_eq]
    exact (bounds x n s).1
  rw [ae_all_iff]
  intro n
  let f := fun s : Seed => weight x n s * A.indicator (fun _ => (1 : ℝ)) (state s n)
  have hm : Measurable f := (weight_meas x n).mul
    ((measurable_const.indicator hA).comp (state_meas n))
  have hi : Integrable f prior := by
    refine (wi n).mono' hm.aestronglyMeasurable (ae_of_all _ fun s => ?_)
    have hp := (bounds x n s).1.le
    by_cases h : state s n ∈ A <;>
      simp [f, Set.indicator, h, Real.norm_eq_abs, abs_of_nonneg hp, hp]
  filter_upwards [averages f hm hi, averages _ (weight_meas x n) (wi n)] with r hn hd
  refine (hn.div hd (pos n).ne').congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  simp only [Pi.div_apply, div_div_div_cancel_right₀ (show (N : ℝ) ≠ 0 by positivity),
    estimate, online_eq, f]
