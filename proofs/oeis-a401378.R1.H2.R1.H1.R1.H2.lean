import OMAReductions.R_oeis_a401378_R1_H2_R1_H1_R1
import Mathlib

/-! Apply Karttunen's primitive divisor theorem and use parity to halve q-1. -/

open Finset

theorem OMA.solution : OMA.R_oeis_a401378_R1_H2_R1_H1_R1.H2 := by
  intro p l hp hl ho
  obtain ⟨q,hq,hdiv,horder⟩ := Karttunen.primitive_prime hp.one_lt hl ho
  have hq₂ := hq.two_le
  have hlarge := Nat.le_of_dvd (by omega : 0 < q-1) horder
  have hl₂ := hl.two_le
  have hodd := hq.odd_of_ne_two (by omega)
  obtain ⟨j,hj⟩ := hodd
  obtain ⟨k,hk⟩ := horder
  have he : Even k := by
    have : Even (l*k) := ⟨j, by omega⟩
    exact (Nat.even_mul.mp this).resolve_left (Nat.not_even_iff_odd.mpr ho)
  obtain ⟨a,ha⟩ := he
  refine ⟨q,hq,hdiv,⟨a,?_⟩,?_,by omega⟩
  · rw [ha,mul_add] at hk
    omega
  · rintro rfl
    have hd := hdiv.trans (dvd_mul_right _ (q-1))
    rw [geom_sum_mul_of_one_le (by omega : 1 ≤ q)] at hd
    have h1 : 1 ≤ q^l := Nat.one_le_pow _ _ (by omega)
    have hbad := Nat.dvd_sub (dvd_pow_self q hl.ne_zero) hd
    rw [show q^l-(q^l-1) = 1 by omega] at hbad
    exact hq.not_dvd_one hbad
