import OMAReductions.R_oeis_a054906_R2_H4_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a054906_R2_H4_R1.H1 := by
  intro y hy hc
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
  refine ⟨q,r,hp,h1,hmin,hr,?_⟩
  have h := OMA.R_oeis_a054906_R2.totient_multiple_le q r
  rw [mul_comm r q,←hr,Nat.totient_prime hp,Nat.mul_sub,mul_one,mul_comm r q,←hr] at h
  have hv : r ≤ y := Nat.le_of_dvd (by omega) hd
  omega


