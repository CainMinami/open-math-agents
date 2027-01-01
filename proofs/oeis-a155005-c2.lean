import OMAStatements.S_oeis_a155005_c2

open OMA.S_oeis_a155005_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a155005_c2.main) := by
  intro h
  have h3 := h 3 (by norm_num)
  have hc : count (1125 * 10 ^ 3) = 5 + 5 * 3 := h3.1.2
  have hval : count (1125 * 10 ^ 3) = 19 := by decide
  omega
