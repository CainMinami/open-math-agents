import OMAReductions.R_oeis_a338998_c2_R1

theorem OMA.solution : OMA.R_oeis_a338998_c2_R1.H1 := by
  intro n y heven hn hy
  by_cases h2 : n = 2
  · subst h2
    have ht : Nat.totient 2 = 1 := by decide
    rw [ht]
    omega
  · have hgt : 2 < n := by omega
    have he : Even (Nat.totient n) := Nat.totient_even hgt
    rw [Nat.even_iff] at he
    have hprod : (y * Nat.totient n) % 2 = 0 := by
      rw [Nat.mul_mod, he, mul_zero, Nat.zero_mod]
    have hsub : (n - 1) % 2 = 1 := by omega
    intro heq
    rw [heq] at hprod
    omega
