import OMAStatements.S_mo_258257_c2

open OMA.S_mo_258257_c2

namespace ExceedanceExample

private noncomputable def law : Fin 3 → ℝ := fun _ => 1 / 3

private noncomputable def P : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1/2, 1/4, 1/4; 1/4, 1/2, 1/4; 1/4, 1/4, 1/2]

private noncomputable def Q : Matrix (Fin 3) (Fin 3) ℝ :=
  !![5/6, 1/12, 1/12; 1/12, 1/12, 5/6; 1/12, 5/6, 1/12]

private noncomputable def levels : Fin 2 → ℝ := fun _ => 2

private theorem validP : StationaryChain law P := by
  refine ⟨?_, ?_, ⟨1, by decide, ?_⟩, ?_, ?_, ?_⟩
  all_goals norm_num [Fin.forall_fin_succ, Fin.sum_univ_succ, law, P]

private theorem validQ : StationaryChain law Q := by
  refine ⟨?_, ?_, ⟨1, by decide, ?_⟩, ?_, ?_, ?_⟩
  all_goals norm_num [Fin.forall_fin_succ, Fin.sum_univ_succ, law, Q]

private theorem correlations :
    0 < stateVar law ∧ corr law P = 1/4 ∧ corr law Q = 3/8 := by
  norm_num [corr, stateVar, mean, value, Fin.sum_univ_succ, law, P, Q]

private theorem reversal :
    countVar law Q levels < countVar law P levels ∧
    covSum law Q levels < covSum law P levels := by
  norm_num [countVar, covSum, hitCov, tailProb, levels, value, Fin.sum_univ_two, Fin.sum_univ_succ,
    law, P, Q]
  change (1 / 12 : ℝ) < 1 / 2
  norm_num

end ExceedanceExample

open ExceedanceExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_258257_c2.main) := by
  intro h
  obtain ⟨hv, hp, hq⟩ := correlations
  have hm := h 3 law P Q validP validQ hv (by rw [hp]; norm_num)
    (by rw [hp, hq]; norm_num) 2 levels
  exact (not_lt_of_ge hm.1) reversal.1
