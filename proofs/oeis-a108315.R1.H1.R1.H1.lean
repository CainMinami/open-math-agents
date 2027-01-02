import OMAReductions.R_oeis_a108315_R1_H1_R1
import Mathlib

open Finset OMA.S_oeis_a108315

theorem OMA.solution : OMA.R_oeis_a108315_R1_H1_R1.H1 := by
  intro x hx ho hc
  let l := (x^2+4).minFac
  have hp : l.Prime := Nat.minFac_prime (by omega)
  have hd : l ∣ x^2+4 := Nat.minFac_dvd _
  have hl : l ≤ x := by
    have hsq : l^2 ≤ x^2+4 := Nat.minFac_sq_le_self (by omega) hc
    by_contra! h
    have := Nat.pow_le_pow_left (show x+1 ≤ l from h) 2
    nlinarith
  let d := x-l
  have he : x = l+d := (Nat.add_sub_of_le hl).symm
  have hd' : l ∣ d^2+4 := by
    have e : x^2+4 = l*(l+2*d)+(d^2+4) := by rw [he]; ring
    rw [e] at hd
    exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp hd
  have hodd : Odd l := by
    rcases hp.eq_two_or_odd with h | h
    · rw [h] at hd
      have hx' := ho.pow (n := 2)
      rw [Nat.odd_iff] at hx'
      omega
    · exact Nat.odd_iff.mpr h
  have lt := hp.two_le
  have hle := Nat.le_of_dvd (by positivity : 0 < d^2+4) hd'
  refine ⟨d,by omega,?_,by omega,l,Nat.mem_divisors.mpr ⟨hd',by positivity⟩,hp,he⟩
  rw [Nat.odd_iff] at ho hodd
  rw [Nat.even_iff]
  omega
