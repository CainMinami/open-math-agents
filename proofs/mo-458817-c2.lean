import OMAStatements.S_mo_458817_c2

open MeasureTheory Filter Set Asymptotics OMA.S_mo_458817_c2
open scoped Topology

private theorem lineResult {n : ℕ} (Ω : Set (E n)) (g : E n → ℝ)
    (u v : X n) (a : ℝ) (h : HasLineDerivAt ℝ (F Ω g) a u v) :
    F Ω g u = (∫ x in Ω ∩ {x | u x = 0 ∧ v x = 0}, g x) ∧ a = 0 := by
  let q := fun x : E n => -u x / v x
  let B := {t : ℝ | 0 < volume {x | q x = t}}
  have hc : B.Countable := Measure.countable_meas_level_set_pos
    (u.continuous.measurable.neg.div v.continuous.measurable)
  let S := (insert (0 : ℝ) B)ᶜ
  have : NeBot (𝓝[S] (0 : ℝ)) :=
    mem_closure_iff_nhdsWithin_neBot.mp (((hc.insert 0).dense_compl ℝ) 0)
  let c := ∫ x in Ω ∩ {x | u x = 0 ∧ v x = 0}, g x
  have he : ∀ᶠ t in 𝓝[S] (0 : ℝ), F Ω g (u + t • v) = c := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hz : volume {x | q x = t} = 0 :=
      nonpos_iff_eq_zero.mp (not_lt.mp (fun hp => ht (Or.inr hp)))
    apply setIntegral_congr_set
    have hn : ∀ᵐ x ∂volume, q x ≠ t := ae_iff.mpr (by simpa using hz)
    filter_upwards [hn] with x hx
    apply propext
    change (x ∈ Ω ∧ u x + t * v x = 0) ↔ (x ∈ Ω ∧ u x = 0 ∧ v x = 0)
    by_cases hv : v x = 0
    · simp [hv]
    · have hne : u x + t * v x ≠ 0 := fun e => hx ((div_eq_iff hv).mpr (by linarith))
      simp [hne, hv]
  have ht : Tendsto (fun t : ℝ => F Ω g (u + t • v)) (𝓝[S] 0) (𝓝 (F Ω g u)) := by
    have hd : HasDerivAt (fun t : ℝ => F Ω g (u + t • v)) a 0 := h
    simpa using hd.continuousAt.continuousWithinAt (s := S) |>.tendsto
  have hu : F Ω g u = c := tendsto_nhds_unique ht (tendsto_const_nhds.congr' (he.mono fun _ eq => eq.symm))
  refine ⟨hu, tendsto_nhds_unique (h.tendsto_slope_zero.mono_left
    (nhdsWithin_mono _ (show S ⊆ {0}ᶜ from fun _ ht h0 => ht (Or.inl h0)))) ?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [he] with t heq
  simp [heq, hu]

theorem OMA.solution : type_of% @OMA.S_mo_458817_c2.main := by
  intro n Ω _ hΩ g hg u
  refine ⟨lineResult Ω g u, ?_, ?_⟩
  · intro L h
    constructor
    · have he := (lineResult Ω g u (BoundedContinuousFunction.const _ 1) _
        (h.hasLineDerivAt _)).1
      simpa using he
    · ext v
      exact (lineResult Ω g u v _ (h.hasLineDerivAt v)).2
  · intro hb
    have hi : IntegrableOn (fun x => ‖g x‖) (closure Ω) :=
      hg.continuousOn.norm.integrableOn_compact hΩ.isCompact_closure
    have bound (w : X n) :
        ‖F Ω g (u + w)‖ ≤ ∫ x in Ω ∩ {x | ‖u x‖ ≤ |‖w‖|}, ‖g x‖ := by
      refine (norm_integral_le_integral_norm _).trans ?_
      apply setIntegral_mono_set (hi.mono_set (inter_subset_left.trans subset_closure))
        (Eventually.of_forall fun x => norm_nonneg _)
      apply Eventually.of_forall
      rintro x ⟨hx, he⟩
      change u x + w x = 0 at he
      refine ⟨hx, ?_⟩
      change ‖u x‖ ≤ |‖w‖|
      rw [eq_neg_of_add_eq_zero_left he, norm_neg, abs_of_nonneg (norm_nonneg _)]
      exact w.norm_coe_le_norm x
    have hu : F Ω g u = 0 := by
      have he := (bound 0).trans (by simpa using (hb 1 one_pos).self_of_nhds :
        (∫ x in Ω ∩ {x | ‖u x‖ ≤ |‖(0 : X n)‖|}, ‖g x‖) ≤ 0)
      simpa using he
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, isLittleO_iff]
    intro ε hε
    have ht : Tendsto (fun w : X n => ‖w‖) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_norm.tendsto (0 : X n))
    filter_upwards [ht.eventually (hb ε hε)] with w hw
    simpa [hu, abs_of_nonneg (norm_nonneg w)] using (bound w).trans hw
