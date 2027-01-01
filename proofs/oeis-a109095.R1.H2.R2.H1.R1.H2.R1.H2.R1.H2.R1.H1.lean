import OMAReductions.R_oeis_a109095_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1

-- OEIS A109095, the two-factor gap case of Surányi's conjecture.
-- This range is covered by Habsieger, arXiv:1903.08370, Theorem 4.
-- Here direct bounds suffice: only 10! could occur and 4 * 10! + 1
-- lies strictly between the squares of 3809 and 3810.
theorem OMA.solution : OMA.R_oeis_a109095_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro N a lo hi _ _ eq
  exfalso
  have ha : a = 10 := by
    have lower := Nat.pow_le_pow_left (show 2401 ≤ 2 * N - 1 by omega) 2
    have upper := Nat.pow_le_pow_left (show 2 * N - 1 ≤ 4799 by omega) 2
    norm_num at lower upper
    by_cases small : a ≤ 9
    · have h : a.factorial ≤ 362880 := Nat.factorial_le small
      omega
    by_cases large : 11 ≤ a
    · have h : 39916800 ≤ a.factorial := Nat.factorial_le large
      omega
    omega
  subst a
  change 14515201 = (2 * N - 1) ^ 2 at eq
  by_cases h : 2 * N - 1 ≤ 3809
  · have bound := Nat.pow_le_pow_left h 2
    norm_num at bound
    omega
  · have bound := Nat.pow_le_pow_left (show 3810 ≤ 2 * N - 1 by omega) 2
    norm_num at bound
    omega
