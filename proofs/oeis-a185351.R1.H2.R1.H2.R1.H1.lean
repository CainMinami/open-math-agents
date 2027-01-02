import OMAReductions.R_oeis_a185351_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a185351_R1_H2_R1_H2_R1.H1 := by
  rintro n hn ⟨_,hs⟩ h
  rw [Nat.mod_eq_of_lt (by omega : n < 324)] at h
  subst n
  have sum : (Nat.divisors 81).sum id = 121 := by decide +kernel
  omega


