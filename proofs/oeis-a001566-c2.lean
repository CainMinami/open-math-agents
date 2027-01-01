import OMAStatements.S_oeis_a001566_c2

open OMA.S_oeis_a001566_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a001566_c2.main) := by
  intro h
  have counterexample : 0 < a 10 ∧ 19 ^ 2 ∣ a 10 := by decide +kernel
  exact h.1 10 (by decide) 19 (by decide) counterexample.2
