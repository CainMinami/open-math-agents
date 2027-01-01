import OMAStatements.S_oeis_a242364_c2

open OMA.S_oeis_a242364_c2

set_option maxHeartbeats 2000000 in
theorem OMA.printedRows :
    g 1 = {1} ∧ g 2 = {0, 2} ∧ g 3 = {-1, 4} ∧
    g 4 = {-3, -2, 3, 8} ∧ g 5 = {-7, -6, -4, 5, 6, 16} ∧
    g 6 = {-15, -14, -12, -8, -5, 7, 9, 10, 12, 32} := by
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a242364_c2.main) := by
  intro h
  have he := (h.2 3 (by decide)).1
  rw [OMA.printedRows.2.2.1] at he
  exact (by decide : (({-1, 4} : Finset ℤ).filter Even).card ≠ 2 * Nat.fib (3 - 2)) he
