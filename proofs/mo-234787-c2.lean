import OMAStatements.S_mo_234787_c2
open MeasureTheory Filter Topology OMA.S_mo_234787_c2
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_mo_234787_c2.main := by
  classical
  intro T hT P hP
  let z : Time T := ⟨0, le_rfl, hT.le⟩
  let u : Time T := ⟨T, hT.le, le_rfl⟩
  have hzu : z < u := hT
  have hm : Measurable (B u) :=
    (continuous_eval_const u : Continuous (B u)).measurable
  have hex : ∃ a : ℝ, P {ω | B u ω = a} = 0 := by
    by_contra! h
    apply Set.not_countable_univ (α := ℝ)
    exact (Measure.countable_meas_level_set_pos (μ := P) hm).mono
      (fun a _ => pos_iff_ne_zero.mpr (h a))
  obtain ⟨a, ha⟩ := hex
  let τ : Path T → Time T := fun ω => if B u ω = a then z else u
  refine ⟨fun _ _ => u, τ, fun _ => ⟨measurable_const, isStoppingTime_const _ _⟩,
    Measurable.ite (measurableSet_eq_fun hm measurable_const) measurable_const measurable_const,
    ?_, ?_⟩
  · intro F
    have he : ∀ᵐ ω ∂P, B u ω ≠ a := by
      rw [ae_iff]
      simpa only [not_not] using ha
    have hi : (∫ ω, F (ω, (τ ω).val) ∂P) = ∫ ω, F (ω, u.val) ∂P := by
      apply integral_congr_ae
      filter_upwards [he] with ω hω
      simp [τ, hω]
    rw [hi]
    exact tendsto_const_nhds
  · intro hs
    have hz := hs z
    have hf : history T z = MeasurableSpace.comap
        (fun ω : Path T => fun j : Set.Iic z => B j.val ω) inferInstance :=
      Filtration.natural_eq_comap (β := fun _ => ℝ) B
        (fun t => (continuous_eval_const t : Continuous (B t)).stronglyMeasurable) z
    change MeasurableSet[history T z] {ω | (τ ω : WithTop (Time T)) ≤ ↑z} at hz
    rw [hf] at hz
    simp only [WithTop.coe_le_coe] at hz
    obtain ⟨s, _, eq⟩ := hz
    let x : Path T := ContinuousMap.const _ a
    let y : Path T := ⟨fun t => a + (t.val : ℝ), by fun_prop⟩
    have same : (fun j : Set.Iic z => B j.val x) = (fun j : Set.Iic z => B j.val y) := by
      funext j
      have hj : j.val.val = 0 := le_antisymm j.property j.val.property.1
      change a = a + (j.val.val : ℝ)
      simp [hj]
    have hx : x ∈ {ω | τ ω ≤ z} := by
      have hx' : B u x = a := rfl
      simp [τ, hx']
    have hy : y ∈ {ω | τ ω ≤ z} := by
      rw [← eq] at hx ⊢
      exact (congrArg (fun f => f ∈ s) same).mp hx
    have hy' : B u y ≠ a := by
      change a + (T : ℝ) ≠ a
      exact ne_of_gt (lt_add_of_pos_right _ (by exact_mod_cast hT))
    exact hzu.not_ge (by simpa [τ, hy'] using hy)
