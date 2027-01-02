import OMAReductions.R_oeis_a088072_R1_H3_R1_H2_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a088072_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro e a b he ha hab
  have hb : Odd b := by
    by_contra h
    have hb2 : 2 ∣ b := by rw [Nat.odd_iff] at h; omega
    have hb4 : 4 ∣ b^2 := pow_dvd_pow_of_dvd hb2 2
    have ha2 : 2 ∣ a := Nat.prime_two.dvd_of_dvd_pow (by omega : 2 ∣ a^e)
    have ha4 : 4 ∣ a^e := dvd_trans (pow_dvd_pow_of_dvd ha2 2) (pow_dvd_pow _ (by omega))
    omega
  have hn : e ≠ 1 := by omega
  have hp := Nat.minFac_prime hn
  obtain ⟨d,hd⟩ := Nat.minFac_dvd e
  have hd0 : 0 < d := by
    by_contra! h
    rw [show d = 0 by omega,mul_zero] at hd
    omega
  have ht : 1 < a^d := one_lt_pow₀ ha hd0.ne'
  have hpow : (a^d)^e.minFac + 2 = b^2 := by
    rw [← pow_mul, Nat.mul_comm d, ← hd]
    exact hab
  refine ⟨e.minFac,a^d,hp,?_,Nat.minFac_le (by omega),ht,hb,hpow⟩
  intro h2
  rw [h2] at hpow
  have hl : a^d < b := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have := Nat.pow_le_pow_left (show a^d+1 ≤ b from hl) 2
  nlinarith
