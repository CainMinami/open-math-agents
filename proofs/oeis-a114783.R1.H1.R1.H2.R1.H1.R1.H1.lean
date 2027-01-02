import OMAReductions.R_oeis_a114783_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-! Force the difference divisible by nine by ruling out three in the sum. -/

open Int

theorem OMA.solution : OMA.R_oeis_a114783_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro k j r s t c q hc hn hs ht
  have hv : (10:ℤ)^k % 3 = 1 := by
    clear ht
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ, Int.mul_emod, ih]; decide
  have hprime : Prime (3:ℤ) := by norm_num
  have hnot : ¬ 3 ∣ s+t := by
    rintro ⟨a,ha⟩
    have hdiv : 3 ∣ c*(1+10^k) := by
      refine ⟨(j+r)*a + 3*r*t,?_⟩
      linear_combination -hs - ht + (j+r)*ha
    rcases hprime.dvd_or_dvd hdiv with h|h <;> rcases hc with hc|hc <;>
      rcases le_total c 0 with hle|hle
    all_goals first | rw [abs_of_nonpos hle] at hc; omega | rw [abs_of_nonneg hle] at hc; omega
  have hd : (3:ℤ)^2 ∣ (s-t)*(s+t) := by
    refine ⟨t^2-c*q,?_⟩
    linear_combination hn
  have hm := hprime.pow_dvd_of_dvd_mul_right 2 hnot hd
  obtain ⟨u,hu⟩ := hm
  exact ⟨u,by linarith⟩
