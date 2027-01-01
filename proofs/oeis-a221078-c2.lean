import OMAStatements.S_oeis_a221078_c2

open OMA.S_oeis_a221078_c2

private theorem coeff_even (n m : ℕ) : 2 ∣ coeff (n + 2) m := by
  rw [coeff, coeff, coeff]
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · exact dvd_mul_of_dvd_left (by omega) _
  · apply dvd_mul_of_dvd_right
    exact dvd_add (dvd_mul_of_dvd_left (by omega) _) (dvd_mul_of_dvd_left (by omega) _)

private theorem tail_even (n : ℕ) : a (n + 2) % 2 = 0 := by
  apply Nat.mod_eq_zero_of_dvd
  unfold a
  exact Finset.dvd_sum fun m _ => dvd_mul_of_dvd_right (coeff_even n m) _

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a221078_c2.main) := by
  intro h
  obtain ⟨t, ht, _, _⟩ := h 2 Nat.prime_two
  obtain ⟨hp, he⟩ := ht.1
  have eq := he 1 le_rfl
  rw [show 1 + t = t - 1 + 2 by omega, tail_even, show a 1 % 2 = 1 by decide] at eq
  contradiction
