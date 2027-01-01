import OMAReductions.R_oeis_a351579_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a351579_R1.H2 := by
  intro p d hp hprime hpd hgap
  unfold OMA.S_oeis_a351579.IsNextPrime
  refine ⟨hpd, by omega, ?_⟩
  intro c hlt hgt
  have hodd : p % 2 = 1 := (Nat.Prime.eq_two_or_odd hprime).resolve_left (by omega)
  rcases hgap with rfl | ⟨rfl, hmod⟩
  · have hc : c = p + 1 := by omega
    have hd : 2 ∣ c := by rw [hc, Nat.dvd_iff_mod_eq_zero]; omega
    exact Nat.not_prime_of_dvd_of_lt hd (by decide) (by omega)
  · have hc : c = p + 1 ∨ c = p + 2 ∨ c = p + 3 := by omega
    rcases hc with rfl | rfl | rfl
    · have hd : 2 ∣ p + 1 := by rw [Nat.dvd_iff_mod_eq_zero]; omega
      exact Nat.not_prime_of_dvd_of_lt hd (by decide) (by omega)
    · have hd : 3 ∣ p + 2 := by rw [Nat.dvd_iff_mod_eq_zero]; omega
      exact Nat.not_prime_of_dvd_of_lt hd (by decide) (by omega)
    · have hd : 2 ∣ p + 3 := by rw [Nat.dvd_iff_mod_eq_zero]; omega
      exact Nat.not_prime_of_dvd_of_lt hd (by decide) (by omega)
