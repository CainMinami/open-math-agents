import OMAStatements.S_oeis_a147640_c2

open OMA.S_oeis_a147640_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a147640_c2.main) := by
  intro h
  have heq : (1701 : ℕ) + 1701 = 1048576 :=
    (h ⟨6, by decide⟩).1.1.2.2.1
  exact (by decide : (1701 : ℕ) + 1701 ≠ 1048576) heq
