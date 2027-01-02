import OMAStatements.S_mo_140686_c2

open MeasureTheory ProbabilityTheory OMA.S_mo_140686_c2

theorem OMA.solution : type_of% @OMA.S_mo_140686_c2.main := by
  intro Ω m P hP n k _ X hX hInd _
  have joint := (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => (hX i).aemeasurable)).mp hInd
  unfold poissonMultinomial
  rw [← joint, Measure.map_map (measurable_of_countable _)
    (measurable_pi_lambda _ hX)]
  congr 1
  funext ω j
  simp [Function.comp_apply, Finset.sum_apply, Pi.single_apply, eq_comm]
