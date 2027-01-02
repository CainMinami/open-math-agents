import OMAReductions.R_oeis_a237123_R1_H1_R1
import Mathlib

open Finset Polynomial

theorem OMA.solution : OMA.R_oeis_a237123_R1_H1_R1.H2 := by
  intro A n k sub h
  let B := (n+1)^2
  change (∏ a ∈ A, (1+(X : ℕ[X])^(a+B))).coeff (n+k*B) ≠ 0 at h
  rw [prod_one_add] at h
  change lcoeff ℕ (n+k*B) (∑ T ∈ A.powerset, ∏ a ∈ T, (X : ℕ[X])^(a+B)) ≠ 0 at h
  rw [map_sum] at h
  obtain ⟨T,hT,ht⟩ := exists_ne_zero_of_sum_ne_zero h
  have ta := mem_powerset.mp hT
  change (∏ a ∈ T, (X : ℕ[X])^(a+B)).coeff (n+k*B) ≠ 0 at ht
  rw [prod_pow_eq_pow_sum, coeff_X_pow, sum_add_distrib, sum_const, smul_eq_mul] at ht
  have eq : n+k*B = (∑ a ∈ T, a) + T.card*B := by
    by_contra ne
    exact ht (if_neg ne)
  have hn : n < B := by unfold B; nlinarith
  have tn := Finset.Subset.trans ta sub
  have tc : T.card ≤ n := by
    have hcard := card_le_card tn
    rw [Nat.card_Icc] at hcard
    omega
  have bound : ∑ a ∈ T, a < B := by
    calc
      _ ≤ ∑ _a ∈ T, n := sum_le_sum fun a h => (mem_Icc.mp (tn h)).2
      _ = T.card*n := by rw [sum_const,smul_eq_mul]
      _ ≤ n*n := Nat.mul_le_mul_right n tc
      _ < B := by unfold B; nlinarith
  have hs := congrArg (fun z => z%B) eq
  change (n+k*B)%B = ((∑ a ∈ T, a) + T.card*B)%B at hs
  rw [Nat.add_mul_mod_self_right,Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt hn,Nat.mod_eq_of_lt bound] at hs
  refine ⟨T,ta,Nat.mul_right_cancel (by omega : 0 < B) ?_,hs.symm⟩
  omega
