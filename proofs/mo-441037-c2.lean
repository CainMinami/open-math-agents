import OMAStatements.S_mo_441037_c2
open MeasureTheory ProbabilityTheory OMA.S_mo_441037_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_441037_c2.main) := by
  intro h
  obtain ⟨σ, _, Ω, inst, P, hP, X, _, marg, trans⟩ :=
    h 0 0 0 (fun t => Real.exp (-t)) continuous_zero continuous_zero
      contDiff_const (contDiff_id.neg.exp) (by intro t _; simp)
      (fun _ _ => Real.exp_pos _)
  have h0 := marg 0 le_rfl
  have h1 := marg 1 zero_le_one
  have hi := (trans 0 1 le_rfl zero_le_one).2.comp
    (measurable_pi_apply (⟨0, le_rfl, le_rfl⟩ : Set.Icc (0 : ℝ) 0)) measurable_id
  change IndepFun (X 0) (innovation 0 0 X 0 1) P at hi
  have he : innovation 0 0 X 0 1 = X 1 - X 0 := by
    funext ω
    simp [innovation, flow]
  rw [he] at hi
  have hv := hi.variance_add h0.2.1 (h1.2.1.sub h0.2.1)
  rw [add_sub_cancel, h1.2.2.2.2, h0.2.2.2.2] at hv
  have hlt : Real.exp (-1) < Real.exp (-0) := Real.exp_lt_exp.mpr (by norm_num)
  linarith [variance_nonneg (X 1 - X 0) P]
