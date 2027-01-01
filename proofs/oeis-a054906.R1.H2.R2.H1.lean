import OMAReductions.R_oeis_a054906_R1_H2_R2
import Mathlib
open OMA.S_oeis_a054906 Finset ArithmeticFunction
theorem OMA.solution : OMA.R_oeis_a054906_R1_H2_R2.H1 := by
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
  have hlt : r < y := by nlinarith [hp.one_lt]
  have hmin : q ≤ r.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime h1.ne').two_le
    ((Nat.minFac_dvd r).trans hd)
  refine ⟨q,r,hp,h1,hmin,hr,?_⟩
  rw [sigma_one_apply]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Nat.divisors_subset_properDivisors (by omega) hd hlt.ne) (fun _ _ _ => Nat.zero_le _)


