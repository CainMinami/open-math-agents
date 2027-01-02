import OMAReductions.R_oeis_a159704_R1_H1_R1_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a159704_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro x hx
  change x.Prime ↔ Nat.Coprime x (Nat.factorial (Nat.sqrt x))
  constructor
  · intro hp
    rw [hp.coprime_iff_not_dvd, hp.dvd_factorial]
    exact not_le.mpr (Nat.sqrt_lt_self hx)
  · intro hc
    by_contra hn
    have hp := Nat.minFac_prime (show x ≠ 1 by omega)
    have hle : x.minFac ≤ x.sqrt :=
      Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) hn)
    exact (hp.coprime_iff_not_dvd.mp
      (hc.of_dvd_left (Nat.minFac_dvd x))) (hp.dvd_factorial.mpr hle)
