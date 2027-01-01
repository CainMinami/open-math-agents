import OMAStatements.S_oeis_a181123_c2

open OMA.S_oeis_a181123_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a181123_c2.main) := by
  intro h
  have oddFive : Odd (5 : ℕ) := ⟨2, by decide⟩
  apply h.2.2 5 (by decide) oddFive 49 (by decide)
  exact ⟨686, 343, by decide, by decide, by decide⟩
