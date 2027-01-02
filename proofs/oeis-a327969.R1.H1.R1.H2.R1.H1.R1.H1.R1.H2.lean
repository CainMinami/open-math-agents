import OMAReductions.R_oeis_a327969_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
The sums `S k = ∑ i < k, ∏ j < i, p_j` equal 1, 3, 9, 39 for k = 1, 2, 3, 4 and are at
least 211 = 1 + 2*3*5*7 for k ≥ 5. So no `S k` lies in (75, 150], which is the whole
statement; the reachability hypothesis is not needed.
-/

namespace Aux

open OMA.S_oeis_a327969

private lemma f0 : (∏ j ∈ Finset.range 0, Nat.nth Nat.Prime j) = 1 := by simp

private lemma f1 : (∏ j ∈ Finset.range 1, Nat.nth Nat.Prime j) = 2 := by
  rw [Finset.prod_range_one, Nat.nth_prime_zero_eq_two]

private lemma f2 : (∏ j ∈ Finset.range 2, Nat.nth Nat.Prime j) = 6 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl]
  rw [Finset.prod_range_succ, f1, Nat.nth_prime_one_eq_three]
  norm_num

private lemma f3 : (∏ j ∈ Finset.range 3, Nat.nth Nat.Prime j) = 30 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl]
  rw [Finset.prod_range_succ, f2, Nat.nth_prime_two_eq_five]
  norm_num

private lemma f4 : (∏ j ∈ Finset.range 4, Nat.nth Nat.Prime j) = 210 := by
  rw [show (4 : ℕ) = 3 + 1 from rfl]
  rw [Finset.prod_range_succ, f3, Nat.nth_prime_three_eq_seven]
  norm_num

private lemma S1 :
    (∑ i ∈ Finset.range 1, ∏ j ∈ Finset.range i, Nat.nth Nat.Prime j) = 1 := by
  rw [Finset.sum_range_one]
  exact f0

private lemma S2 :
    (∑ i ∈ Finset.range 2, ∏ j ∈ Finset.range i, Nat.nth Nat.Prime j) = 3 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl]
  rw [Finset.sum_range_succ, S1, f1]

private lemma S3 :
    (∑ i ∈ Finset.range 3, ∏ j ∈ Finset.range i, Nat.nth Nat.Prime j) = 9 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl]
  rw [Finset.sum_range_succ, S2, f2]

private lemma S4 :
    (∑ i ∈ Finset.range 4, ∏ j ∈ Finset.range i, Nat.nth Nat.Prime j) = 39 := by
  rw [show (4 : ℕ) = 3 + 1 from rfl]
  rw [Finset.sum_range_succ, S3, f3]

private lemma S5 :
    (∑ i ∈ Finset.range 5, ∏ j ∈ Finset.range i, Nat.nth Nat.Prime j) = 249 := by
  rw [show (5 : ℕ) = 4 + 1 from rfl]
  rw [Finset.sum_range_succ, S4, f4]

end Aux

theorem OMA.solution :
    OMA.R_oeis_a327969_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro u hlo hle hreach k hk h
  by_cases hk4 : k ≤ 4
  · interval_cases k
    · rw [Aux.S1] at h; omega
    · rw [Aux.S2] at h; omega
    · rw [Aux.S3] at h; omega
    · rw [Aux.S4] at h; omega
  · have h5 : 5 ≤ k := by omega
    have hlow :
        (∑ i ∈ Finset.range 5, ∏ j ∈ Finset.range i, Nat.nth Nat.Prime j) ≤
          ∑ i ∈ Finset.range k, ∏ j ∈ Finset.range i, Nat.nth Nat.Prime j :=
      Finset.sum_le_sum_of_subset (Finset.range_mono h5)
    rw [Aux.S5] at hlow
    omega
