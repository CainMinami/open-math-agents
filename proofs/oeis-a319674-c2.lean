import OMAStatements.S_oeis_a319674_c2

open OMA.S_oeis_a319674_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a319674_c2.main) := by
  intro h
  have ha : a 1 = 1 := by norm_num [a, Finset.Icc_self]
  have absent : ∀ m : ℕ, 1 ≤ m → A047235 m ≠ 1 := by
    intro m _
    unfold A047235
    omega
  have bad := ((h 1 le_rfl).1 (by norm_num [ha])).2 absent
  norm_num [ha] at bad
