import OMAReductions.R_OeisA92243_conjecture5_R1_H2_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_OeisA92243_conjecture5_R1_H2_R1_H1_R1.H1 := by
  constructor
  · exact fun i j h => Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.succ_lt_succ h)
  intro p hp
  by_cases he : p = 2
  · subst p
    refine ⟨1, by decide, fun i hi => ?_⟩
    change 2^(i+1) % 2 = 1 % 2 at hi
    rw [pow_succ, Nat.mul_mod_left] at hi
    omega
  · refine ⟨0,hp.pos,fun i hi => ?_⟩
    have hdiv := hp.dvd_of_dvd_pow (Nat.modEq_zero_iff_dvd.mp hi)
    exact he ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdiv)
