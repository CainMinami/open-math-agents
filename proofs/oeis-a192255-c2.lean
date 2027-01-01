import OMAStatements.S_oeis_a192255_c2

open Polynomial OMA.S_oeis_a192255_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a192255_c2.main) := by
  intro h
  have first := h 1 le_rfl
  have ha : a 1 = 0 := by
    change ((1 : ℤ[X]) %ₘ (X ^ 2 - X - 1)).coeff 1 = 0
    apply coeff_eq_zero_of_degree_lt
    apply lt_of_le_of_lt degree_modByMonic_le_left
    simp
  rw [ha, show Finset.Icc 1 (1 + 1 : ℕ) = {1, 2} by decide] at first
  norm_num [Nat.fib] at first
