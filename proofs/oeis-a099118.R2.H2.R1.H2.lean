import OMAReductions.R_oeis_a099118_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a099118_R2_H2_R1.H2 := by
  intro n p q hn hp hq hne hd he
  obtain ⟨d,y,hy,hf⟩ := Nat.sq_mul_squarefree (n*(n+1))
  rw [mul_comm] at hy
  have hpos : 0 < d*y^2 := by rw [hy]; positivity
  have hy0 : 0 < y := by
    by_contra! h
    rw [show y=0 by omega] at hpos
    simp at hpos
  have hd1 : 1 < d := by
    by_contra! h
    interval_cases d
    · simp at hpos
    · rw [one_mul] at hy
      rcases le_or_gt y n with ht | ht
      · have := Nat.pow_le_pow_left ht 2
        nlinarith
      · have := Nat.pow_le_pow_left (show n+1 ≤ y from ht) 2
        nlinarith
  have lift (r : ℕ) (hr : r.Prime) (hrd : r^2 ∣ n*(n+1)) : r ∣ y := by
    rw [← hy] at hrd
    by_contra h
    have hc := (hr.coprime_iff_not_dvd.mpr h).pow 2 2
    have hsq := hc.dvd_of_dvd_mul_right hrd
    rw [pow_two] at hsq
    exact Nat.squarefree_iff_prime_squarefree.mp hf r hr hsq
  have h1 := lift p hp (dvd_mul_of_dvd_left hd _)
  have h2 := lift q hq (dvd_mul_of_dvd_right he _)
  have hdiv := ((Nat.coprime_primes hp hq).mpr hne).mul_dvd_of_dvd_of_dvd h1 h2
  refine ⟨d,y,hd1,hf,hy0,hdiv,hy,?_⟩
  nlinarith only [hy]
