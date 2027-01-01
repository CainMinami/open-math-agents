import OMAReductions.R_oeis_a092356_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_oeis_a092356_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro s e hs g
  let m := ∏ p ∈ s, p ^ e p
  have hm : 0 < m := Finset.prod_pos fun p hp => pow_pos (hs p hp).1.pos _
  have ho : Nat.Coprime 2 m := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by
      have := (hs p hp).2
      omega)).pow_right _
  have hodd : m % 2 = 1 := by
    have := Nat.prime_two.coprime_iff_not_dvd.mp ho
    omega
  have hg : ∀ p ∈ s, 0 < g p := by
    intro p hp
    exact sum_pos (fun i _ => pow_pos (hs p hp).1.pos i) (nonempty_range_iff.mpr (by omega))
  have prod : (∑ d ∈ m.divisors, d) = ∏ p ∈ s, g p := by
    rw [← ArithmeticFunction.sigma_one_apply]
    unfold m
    rw [ArithmeticFunction.isMultiplicative_sigma.map_prod (fun p => p ^ e p) s]
    · exact prod_congr rfl fun p hp => ArithmeticFunction.sigma_one_apply_prime_pow (hs p hp).1
    · intro p hp q hq hpq
      exact (((Nat.coprime_primes (hs p hp).1 (hs q hq).1).mpr hpq).pow_left _).pow_right _
  refine ⟨m, hm, hodd, ?_, ?_, ?_⟩
  · rw [prod]
    exact Finset.prod_pos hg
  · intro q
    exact Nat.factorization_prod_apply (g := fun p => p ^ e p)
      (fun p hp => (pow_pos (hs p hp).1.pos _).ne')
  · intro q
    rw [prod]
    exact Nat.factorization_prod_apply (g := g) (fun p hp => (hg p hp).ne')
