import OMAReductions.R_oeis_a247225_R1_H2_R1_H2_R1
import Mathlib

/-!
# An odd prime divisor of an even number is at most half of it

If `p` is an odd prime dividing the even number `m`, then `2` and `p` are coprime and both
divide `m`, so `2 * p` divides `m`. For `m ≠ 0` this gives `2 * p ≤ m`.
-/

theorem OMA.solution : OMA.R_oeis_a247225_R1_H2_R1_H2_R1.H2 := by
  intro m p he hp hodd hdvd
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Or.inl rfl
  refine Or.inr ?_
  have h2 : (2 : ℕ) ∣ m := even_iff_two_dvd.mp he
  have hne : p ≠ 2 := by
    rintro rfl
    rw [Nat.odd_iff] at hodd
    omega
  have hcop : Nat.Coprime 2 p :=
    (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hne)
  exact Nat.le_of_dvd hm (hcop.mul_dvd_of_dvd_of_dvd h2 hdvd)
