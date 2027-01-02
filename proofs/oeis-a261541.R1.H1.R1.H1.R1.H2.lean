import OMAReductions.R_oeis_a261541_R1_H1_R1_H1_R1
import Mathlib

/-! Exact inclusion-exclusion for sextuplets on dyadic intervals. -/

open OMA.R_oeis_a261541_R1_H1_R1 Finset ArithmeticFunction

set_option maxHeartbeats 850000 in
theorem OMA.solution : OMA.R_oeis_a261541_R1_H1_R1_H1_R1.H2 := by
  intro M x hx hl hu
  constructor
  · intro hc
    refine Nat.prime_def_le_sqrt.mpr ⟨hx,?_⟩
    intro d hd hdx hdv
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 by omega)
    have hpM := (Nat.le_of_dvd (by omega) hpd).trans (hdx.trans (Nat.sqrt_le_sqrt hu))
    have hg := Nat.dvd_gcd (hpd.trans hdv) (hp.dvd_primorial_iff.mpr hpM)
    rw [hc.gcd_eq_one] at hg
    exact hp.ne_one (Nat.eq_one_of_dvd_one hg)
  · intro hp
    rw [hp.coprime_iff_not_dvd,hp.dvd_primorial_iff]
    exact hl.not_ge
