import OMAStatements.S_oeis_a380971_c2

open OMA.S_oeis_a380971_c2 Polynomial

private theorem row_two : R 2 = X := by
  have z : R 0 = 0 := by rw [R]; simp
  have o : R 1 = 0 := by rw [R]; norm_num [z]
  have w : wt 1 = 1 := by decide
  rw [R]
  norm_num [w, o, Finset.Icc_self]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a380971_c2.main) := by
  intro claims
  have h := claims.1 1 2
  have w : wt 2 = 1 := by decide
  have u : b 10 = 5 := by decide +kernel
  have v : b 2 = 2 := by decide +kernel
  norm_num [w, Finset.Icc_self, T, row_two, u, v] at h
