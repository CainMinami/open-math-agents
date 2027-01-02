import OMAReductions.R_oeis_a108315_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a108315_R1_H2_R1.H1 := by
  intro x hx ho hr hc
  let l := (x^3+152).minFac
  have hp : l.Prime := Nat.minFac_prime (by omega)
  have hd : l ∣ x^3+152 := Nat.minFac_dvd _
  have hl : x < l := by
    by_contra! h
    have hle := Nat.pow_le_pow_left h 3
    change x^3+152 < l^3 at hr
    omega
  have hu : l ≤ x^2 := by
    have hs : l^2 ≤ x^3+152 := Nat.minFac_sq_le_self (by omega) hc
    by_contra! h
    have ht := Nat.pow_le_pow_left (show x^2+1 ≤ l from h) 2
    nlinarith only [hs,ht,show x^3 ≤ x^4 from Nat.pow_le_pow_right (by omega) (by decide),
      Nat.pow_le_pow_left hx 2]
  let d := l-x
  have he : x+d=l := Nat.add_sub_of_le hl.le
  have hv : x+d ∣ x^3+152 := he.symm ▸ hd
  have hadd : x+d ∣ x^3+d^3 := by
    apply (Nat.dvd_add_left (dvd_mul_right (x+d) (x*d))).mp
    rw [show x^3+d^3+(x+d)*(x*d) = (x+d)*(x^2+d^2) by ring]
    exact dvd_mul_right _ _
  have hlt : 152 ≤ d^3 := by
    by_contra! h
    have ht := Nat.dvd_sub hv hadd
    rw [Nat.add_sub_add_left] at ht
    have := Nat.le_of_dvd (by omega : 0 < 152-d^3) ht
    omega
  have hne : 152 < d^3 := by
    by_cases h : d ≤ 5
    · have := Nat.pow_le_pow_left h 3
      omega
    · have := Nat.pow_le_pow_left (show 6 ≤ d by omega) 3
      omega
  have hdiv := Nat.dvd_sub hadd hv
  rw [Nat.add_sub_add_left] at hdiv
  have := Nat.le_of_dvd (by omega : 0 < d^3-152) hdiv
  have hodd := hp.eq_two_or_odd
  rw [Nat.odd_iff] at ho
  refine ⟨d,?_,by omega,by omega,he.symm ▸ hp,hdiv⟩
  rw [Nat.even_iff]
  omega
