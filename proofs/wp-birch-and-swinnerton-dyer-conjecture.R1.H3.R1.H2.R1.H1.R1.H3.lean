import OMAReductions.R_wp_birch_and_swinnerton_dyer_conjecture_R1_H3_R1_H2_R1_H1_R1

-- Step wp-birch-and-swinnerton-dyer-conjecture.R1.H3.R1.H2.R1.H1.R1.H3: hypothesis H3 of reduction wp-birch-and-swinnerton-dyer-conjecture.R1.H3.R1.H2.R1.H1.R1
-- Credit: @PythonProgrammer77

theorem OMA.solution : OMA.R_wp_birch_and_swinnerton_dyer_conjecture_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro L' g hg hg1 heq
  have hlin : AnalyticAt ℂ (fun s : ℂ => s - 1) 1 :=
    analyticAt_id.sub analyticAt_const
  have hprod : AnalyticAt ℂ (fun s : ℂ => (s - 1) * g s) 1 := hlin.mul hg
  have hL'_an : AnalyticAt ℂ L' 1 := hprod.congr (Filter.EventuallyEq.symm heq)
  have hL'1 : L' 1 = 0 := by
    have h0 : L' 1 = (1 - 1) * g 1 := Filter.EventuallyEq.eq_of_nhds heq
    simp [h0]
  have hderiv : deriv L' 1 = g 1 := by
    have hd1 : HasDerivAt (fun s : ℂ => s - 1) 1 1 := (hasDerivAt_id (1 : ℂ)).sub_const 1
    have hd2 : HasDerivAt g (deriv g 1) 1 := hg.differentiableAt.hasDerivAt
    have hdm : HasDerivAt (fun s : ℂ => (s - 1) * g s) (1 * g 1 + (1 - 1) * deriv g 1) 1 :=
      hd1.mul hd2
    have hdm' : HasDerivAt L' (g 1) 1 := by
      refine (hdm.congr_of_eventuallyEq heq).congr_deriv ?_
      ring
    exact hdm'.deriv
  refine ⟨hL'_an, hL'1, ?_⟩
  rw [iteratedDeriv_one, hderiv]
  exact hg1
