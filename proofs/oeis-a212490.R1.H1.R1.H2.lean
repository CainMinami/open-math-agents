import OMAReductions.R_oeis_a212490_R1_H1_R1

-- Step oeis-a212490.R1.H1.R1.H2
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

open ArithmeticFunction

private lemma geom_two (n : ℕ) : ∑ k ∈ Finset.range n, 2 ^ k = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    omega

theorem OMA.solution : OMA.R_oeis_a212490_R1_H1_R1.H2 := by
  intro i q hq hpow
  have hqodd : q ≠ 2 := by
    intro h
    subst h
    have h3 : 3 = 2 ^ (i + 2) := by omega
    have heven : 2 ∣ 2 ^ (i + 2) := dvd_pow_self 2 (by omega)
    omega
  have hcop : Nat.Coprime (2 ^ (i + 1)) q :=
    Nat.Coprime.pow_left _ ((Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm hqodd))
  have hpos : 0 < 2 ^ (i + 1) * q := Nat.mul_pos (pow_pos (by decide) _) hq.pos
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul hpos, ← sigma_one_apply]
  have hsig : sigma 1 (2 ^ (i + 1) * q) = sigma 1 (2 ^ (i + 1)) * sigma 1 q :=
    isMultiplicative_sigma.map_mul_of_coprime hcop
  have hqsig : sigma 1 q = q + 1 := by
    rw [show q = q ^ 1 by simp, sigma_one_apply_prime_pow hq]
    simp
  rw [hsig, sigma_one_apply_prime_pow Nat.prime_two, geom_two, hqsig]
  have hsub : 2 ^ (i + 1 + 1) - 1 = q := by
    rw [show i + 1 + 1 = i + 2 by omega, ← hpow]
    exact Nat.add_sub_cancel q 1
  rw [hsub, hpow]
  ring
