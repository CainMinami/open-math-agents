import OMAReductions.R_oeis_a390549_R1_H1_R1_H2_R1
import Mathlib
open Finset OMA.S_oeis_a390549

theorem OMA.solution : OMA.R_oeis_a390549_R1_H1_R1_H2_R1.H1 := by
  intro n X b lo hi p safe
  have hp : 2 ≤ p := (Nat.prime_nth_prime _).two_le
  have low : 1 < Q n b := by
    change 1 < p + _
    omega
  have size : Q n b ≤ (p+n) * X^(p-2) := by
    have u : 1 ≤ X^(p-2) := Nat.one_le_pow _ _ (by omega)
    have s : (∑ k ∈ range (n-1), b ^ (p - Nat.nth Nat.Prime k)) ≤ n * X^(p-2) := by
      calc
        _ ≤ ∑ _k ∈ range (n-1), X^(p-2) := by
          refine sum_le_sum fun k _ => ?_
          exact (Nat.pow_le_pow_left hi _).trans (Nat.pow_le_pow_right (by omega)
            (Nat.sub_le_sub_left (Nat.prime_nth_prime k).two_le p))
        _ = (n-1) * X^(p-2) := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    rw [add_mul]
    exact Nat.add_le_add (by simpa using Nat.mul_le_mul_left p u) s
  by_contra! fail
  let q := (Q n b).minFac
  have pr : q.Prime := Nat.minFac_prime (by omega)
  have e := (ZMod.natCast_eq_zero_iff (Q n b) q).mpr (Nat.minFac_dvd _)
  apply safe q pr (fail.trans size)
  unfold Q at e
  push_cast at e
  exact e
