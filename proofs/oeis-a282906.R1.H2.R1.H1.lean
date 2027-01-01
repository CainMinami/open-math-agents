import OMAReductions.R_oeis_a282906_R1_H2_R1
import Mathlib

open OMA.S_oeis_a282906

private lemma isPrimePartialSum_five : IsPrimePartialSum 5 := by
  refine ⟨2, by decide, ?_⟩
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  have hp0 : Nat.nth Nat.Prime 0 = 2 := Nat.nth_prime_zero_eq_two
  have hp1 : Nat.nth Nat.Prime 1 = 3 := Nat.nth_prime_one_eq_three
  omega

theorem OMA.solution : OMA.R_oeis_a282906_R1_H2_R1.H1 := by
  intro heven n hn
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · obtain ⟨r, b, hr, hb, hsum⟩ := heven (k + k) (by omega) ⟨k, rfl⟩
    exact ⟨r, b, by omega, hb, hsum⟩
  · have hm_gt : 9994 < 2 * k + 1 - 5 := by omega
    have hm_even : Even (2 * k + 1 - 5) := ⟨k - 2, by omega⟩
    obtain ⟨r, b, hr, hb, hsum⟩ := heven (2 * k + 1 - 5) hm_gt hm_even
    refine ⟨r + 1, Fin.cons 5 b, by omega, ?_, ?_⟩
    · intro i
      refine Fin.cases isPrimePartialSum_five hb i
    · rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
      omega
