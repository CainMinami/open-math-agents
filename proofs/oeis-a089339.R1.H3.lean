import OMAReductions.R_oeis_a089339_R1

theorem OMA.solution : OMA.R_oeis_a089339_R1.H3 := by
  unfold OMA.R_oeis_a089339_R1.H3
  intro d p hd h1 h2
  have hp : p ≠ 0 := by
    intro h; subst h; have := Nat.one_le_pow (d - 1) 10 (by norm_num); omega
  rw [Nat.length_digits 10 p (by norm_num) hp]
  have hl : Nat.log 10 p = d - 1 := Nat.log_eq_of_pow_le_of_lt_pow h1 (by rwa [Nat.sub_add_cancel hd])
  omega
