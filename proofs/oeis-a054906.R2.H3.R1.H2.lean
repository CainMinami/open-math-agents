import OMAReductions.R_oeis_a054906_R2_H3_R1
import Mathlib
open OMA.R_oeis_a054906_R2 ArithmeticFunction

theorem OMA.solution : OMA.R_oeis_a054906_R2_H3_R1.H2 := by
  intro y hy hc D
  let q := y.minFac
  have hp : q.Prime := Nat.minFac_prime hy.ne'
  obtain ⟨r,hr⟩ := Nat.minFac_dvd y
  change y = q*r at hr
  have h1 : 1 < r := by
    by_contra! hr'
    interval_cases r
    · simp at hr;omega
    · rw [mul_one] at hr
      exact hc (hr.symm ▸ hp)
  have hd : r ∣ y := ⟨q,by rw [mul_comm,←hr]⟩
  have hmin : q ≤ r.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime h1.ne').two_le
    ((Nat.minFac_dvd r).trans hd)
  by_cases h : r.Prime
  · exact Or.inl ⟨q,r,hp,h,hmin.trans (Nat.minFac_le (by omega)),hr⟩
  have hlt : r < y := by nlinarith [hp.one_lt]
  have hsum : sigma 1 r ≤ ∑ d ∈ y.properDivisors, d := by
    rw [sigma_one_apply]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Nat.divisors_subset_properDivisors (by omega) hd hlt.ne) (fun _ _ _ => Nat.zero_le _)
  have hpos : 0 < ∑ d ∈ r.properDivisors, d := Finset.sum_pos
    (fun _ h => Nat.pos_of_mem_properDivisors h) ⟨1,Nat.one_mem_properDivisors_iff_one_lt.mpr h1⟩
  rw [sigma_eq_sum_add] at hsum
  have hD : r ≤ D := by unfold D;omega
  have hsq : q^2 ≤ r := (Nat.pow_le_pow_left hmin 2).trans (Nat.minFac_sq_le_self (by omega) h)
  right
  constructor
  · calc
      _ = q^2 * r^2 := by rw [hr,mul_pow]
      _ ≤ r * r^2 := Nat.mul_le_mul_right _ hsq
      _ = r^3 := by ring
      _ ≤ _ := Nat.pow_le_pow_left hD 3
  · intro he
    have heq : q = 2 := (Nat.minFac_eq_two_iff y).mpr (even_iff_two_dvd.mp he)
    rw [hr,heq]
    omega

