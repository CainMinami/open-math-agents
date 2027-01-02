import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R4
import Mathlib

-- Credit: @perturbedmuffin

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R4.H1 := by
  intro c a S hc ha b u d E _ hS heq
  have h1 : ∀ p ∈ S, 1 + p ≠ 0 := fun p _ => by omega
  have hu : u ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by positivity
  have z : (∏ p ∈ S, p).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd <| by
    rw [Nat.prime_two.prime.dvd_finset_prod_iff]
    rintro ⟨p, hp, h⟩
    refine (hS p hp).2 ?_
    rw [← (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hS p hp).1).mp h]
    exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c
  have key := congrArg (Nat.factorization · 2) heq
  have hc0 := hc.pos.ne'
  rw [show 2 * b = 2 ^ (a + 1) * c by unfold b; ring,
    Nat.factorization_mul hu (Finset.prod_ne_zero_iff.mpr h1),
    Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).1.ne_zero),
    Nat.factorization_mul (by positivity) hc0] at key
  simp [Nat.factorization_prod_apply h1, z, Nat.factorization_eq_zero_of_not_dvd hc.not_two_dvd_nat,
    Nat.prime_two.factorization_pow] at key
  have := (Finset.card_nsmul_le_sum E _ 5 fun q hq =>
      (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp (Finset.mem_filter.mp hq).2.2).trans
    (Finset.sum_le_sum_of_subset (f := fun p => (1 + p).factorization 2) (Finset.filter_subset _ _ : E ⊆ S))
  rw [smul_eq_mul] at this
  omega
