import OMAStatements.S_mo_134218_c2

open MeasureTheory Filter OMA.S_mo_134218_c2
open scoped Topology ENNReal

private theorem kink {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E → E) (v : E) (hv : ‖v‖ = 1) (ha : ∀ t : ℝ, A (t • v) = |t| • v) :
    ¬ DifferentiableAt ℝ A 0 := by
  obtain ⟨g, -, hg⟩ := exists_dual_vector'' ℝ v
  rw [hv] at hg
  intro h
  have hd : DifferentiableAt ℝ (fun t : ℝ => t • v) 0 := by fun_prop
  have he : (fun t : ℝ => g (A (t • v))) = abs := by
    funext t
    simp [ha, hg]
  apply not_differentiableAt_abs_zero
  rw [← he]
  have h' : DifferentiableAt ℝ A ((0 : ℝ) • v) := by simpa
  exact g.differentiableAt.comp 0 (h'.comp 0 hd)

private theorem completeX : CompleteSpace X := by
  have hc : IsClosed (↑intersection : Set (Lp ℝ 1 (volume : Measure ℝ) × Lp ℝ 2 (volume : Measure ℝ))) := by
    apply IsSeqClosed.isClosed
    intro u x hu hx
    have h₁ := tendstoInMeasure_of_tendsto_Lp hx.fst_nhds
    have h₂ := tendstoInMeasure_of_tendsto_Lp hx.snd_nhds
    exact tendstoInMeasure_ae_unique h₁ (h₂.congr_left
      (fun n => (show ⇑(u n).1 =ᵐ[volume] ⇑(u n).2 from hu n).symm))
  exact hc.completeSpace_coe

private theorem unitX : ∃ v : X, ‖v.val.1‖ = 1 ∧ ‖v.val.2‖ = 1 := by
  have hs : MeasurableSet (Set.Icc (0 : ℝ) 1) := measurableSet_Icc
  have hm : volume (Set.Icc (0 : ℝ) 1) ≠ ∞ := by simp
  let v : X := ⟨(indicatorConstLp 1 hs hm (1 : ℝ), indicatorConstLp 2 hs hm (1 : ℝ)), by
    change ⇑(indicatorConstLp 1 hs hm (1 : ℝ)) =ᵐ[volume] ⇑(indicatorConstLp 2 hs hm (1 : ℝ))
    exact indicatorConstLp_coeFn.trans indicatorConstLp_coeFn.symm⟩
  refine ⟨v, ?_, ?_⟩
  · change ‖indicatorConstLp 1 hs hm (1 : ℝ)‖ = 1
    rw [norm_indicatorConstLp (by simp) (by simp)]
    simp [measureReal_def]
  · change ‖indicatorConstLp 2 hs hm (1 : ℝ)‖ = 1
    rw [norm_indicatorConstLp (by simp) (by simp)]
    simp [measureReal_def]

theorem OMA.solution : type_of% @OMA.S_mo_134218_c2.main := by
  refine ⟨?_, completeX, ?_, ?_⟩
  · intro E F _ _ _ _ _ _ f x
    constructor
    · exact exists_congr fun D => hasFDerivAt_iff_isLittleO_nhds_zero
    · constructor
      · rintro ⟨p, r, hr⟩
        exact ⟨p, r, hr.r_pos, hr.r_le, fun _ hy => hr.hasSum hy⟩
      · rintro ⟨p, r, hp, hl, hs⟩
        exact ⟨p, r, hl, hp, fun {y} hy => hs y hy⟩
  · refine ⟨fun _ => 0, ?_, fun _ => analyticAt_const⟩
    intro u
    change ‖(0 : Lp ℝ 1 (volume : Measure ℝ))‖ ≤ _ ∧ ‖(0 : Lp ℝ 2 (volume : Measure ℝ))‖ ≤ _
    simp only [norm_zero, and_self]
    positivity
  · obtain ⟨v, h₁, h₂⟩ := unitX
    let A : X → X := fun u => ‖u.val.2‖ • v
    have hv : ‖v‖ = 1 := by
      change max ‖v.val.1‖ ‖v.val.2‖ = 1
      simp [h₁, h₂]
    have hn : ¬ DifferentiableAt ℝ A 0 := by
      apply kink A v hv
      intro t
      change ‖t • v.val.2‖ • v = _
      simp [norm_smul, h₂]
    refine ⟨A, ?_, ?_, hn, fun ha => hn ha.differentiableAt⟩
    · intro u
      change ‖‖u.val.2‖ • v.val.1‖ ≤ _ ∧ ‖‖u.val.2‖ • v.val.2‖ ≤ _
      simp only [norm_smul, norm_norm, h₁, h₂, mul_one, and_self]
      exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (norm_nonneg _))
    · exact continuous_subtype_val.snd.norm.smul continuous_const
