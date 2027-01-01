import OMAReductions.R_oeis_a307532_R1_H2_R1

-- Step oeis-a307532.R1.H2.R1.H1
-- Reduction by @fak3plastic. Proof written by Claude Code (Claude Opus) agents for @GusEllerm.
-- 2^(2^n) - 1 divides 2^(p-1) - 1 because 2^n divides p - 1; p divides 2^(p-1) - 1 by
-- Fermat's little theorem; and the two factors are coprime since p > 2^(2^n) - 1 > 0.
theorem OMA.solution : OMA.R_oeis_a307532_R1_H2_R1.H1 := by
  intro n p _ hp hgt hdvd
  have h2le : 2 ≤ 2 ^ (2 ^ n) :=
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
  have h1 : 2 ^ (2 ^ n) - 1 ∣ 2 ^ (p - 1) - 1 := Nat.pow_sub_one_dvd_pow_sub_one 2 hdvd
  have hp2 : p ≠ 2 := by omega
  have h2 : p ∣ 2 ^ (p - 1) - 1 := by
    have hc : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2)
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by norm_num))).mp
      (Nat.ModEq.pow_card_sub_one_eq_one hp hc).symm
  have hcop : Nat.Coprime (2 ^ (2 ^ n) - 1) p := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
    intro h
    have hpos : 0 < 2 ^ (2 ^ n) - 1 := by omega
    have := Nat.le_of_dvd hpos h
    omega
  exact hcop.mul_dvd_of_dvd_of_dvd h1 h2
