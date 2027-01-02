import OMAReductions.R_oeis_a334086_R1_H2_R1_H1_R1
import Mathlib

open OMA.S_oeis_a334086 (Rep)
open OMA.R_oeis_a334086_R1_H2_R1
open Finset

private theorem smallD (m : ℕ) (hm : 0 < m) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ p ∣ m) (he : Even s.card)
    (h : ∀ p ∈ s, m < p^2) : s = ∅ := by
  by_contra hne
  have hc := card_pos.mpr (nonempty_iff_ne_empty.mpr hne)
  obtain ⟨k,hk⟩ := he
  obtain ⟨p,hp,q,hq,hpq⟩ := one_lt_card.mp (show 1 < s.card by omega)
  obtain ⟨h1,h2⟩ := hs p hp
  obtain ⟨h3,h4⟩ := hs q hq
  have h5 := Nat.le_of_dvd hm ((Nat.coprime_primes h1 h3 |>.mpr hpq).mul_dvd_of_dvd_of_dvd h2 h4)
  rcases le_total p q with hl|hl
  · exact (h p hp).not_ge (by rw [pow_two]; exact (Nat.mul_le_mul_left _ hl).trans h5)
  · exact (h q hq).not_ge (by rw [pow_two]; exact (Nat.mul_le_mul_right _ hl).trans h5)

theorem OMA.solution : OMA.R_oeis_a334086_R1_H2_R1_H1_R1.H3 := smallD
