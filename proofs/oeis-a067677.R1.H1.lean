import OMAReductions.R_oeis_a067677_R1
import Mathlib.NumberTheory.PrimeCounting

theorem OMA.solution : OMA.R_oeis_a067677_R1.H1 := by
  intro k
  induction k with
  | zero =>
    rw [Nat.nth_prime_zero_eq_two]
    decide
  | succ k ih =>
    have hlt : Nat.nth Nat.Prime k < Nat.nth Nat.Prime (k + 1) :=
      (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr k.lt_succ_self
    have hp : Nat.Prime (Nat.nth Nat.Prime k) := Nat.prime_nth_prime k
    by_cases hk : k = 0
    · subst hk
      rw [Nat.nth_prime_zero_eq_two] at hlt
      omega
    · have hodd : Nat.nth Nat.Prime k % 2 = 1 := by
        rcases hp.eq_two_or_odd with h2 | hmod
        · have hinj := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective
          have : k = 0 := hinj (h2.trans Nat.nth_prime_zero_eq_two.symm)
          exact (hk this).elim
        · exact hmod
      have hnot : ¬ Nat.Prime (Nat.nth Nat.Prime k + 1) := by
        have he : 2 ∣ Nat.nth Nat.Prime k + 1 := by
          rw [Nat.dvd_iff_mod_eq_zero]
          omega
        have hmul : 2 * ((Nat.nth Nat.Prime k + 1) / 2) = Nat.nth Nat.Prime k + 1 :=
          Nat.mul_div_cancel' he
        have hhalf : (Nat.nth Nat.Prime k + 1) / 2 ≠ 1 := by
          have hge : 3 ≤ Nat.nth Nat.Prime k := by
            have : 2 * k + 1 ≤ Nat.nth Nat.Prime k := ih
            omega
          omega
        rw [← hmul]
        exact Nat.not_prime_mul (by decide : (2 : ℕ) ≠ 1) hhalf
      have hstep : Nat.nth Nat.Prime k + 2 ≤ Nat.nth Nat.Prime (k + 1) := by
        have hle : Nat.nth Nat.Prime k + 1 ≤ Nat.nth Nat.Prime (k + 1) := Nat.succ_le_of_lt hlt
        rcases eq_or_lt_of_le hle with h | h
        · exact (hnot (h ▸ Nat.prime_nth_prime (k + 1))).elim
        · omega
      omega
