import OMAStatements.S_oeis_a232193_c2

open OMA.S_oeis_a232193_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a232193_c2.main) := by
  intro h
  exact (by decide +kernel : a232193 3 ≠ (partialSum 4).num) (h 3 (by decide))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem OMA.shifted_counterexample :
    a232193 16 = 362555126427073 ∧ a232193 16 ≠ (partialSum 16).num := by
  decide +kernel
