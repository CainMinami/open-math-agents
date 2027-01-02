import OMAReductions.R_EuclidNumbers_infinite_prime_euclid_numbers_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

-- Step EuclidNumbers.infinite_prime_euclid_numbers.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction EuclidNumbers.infinite_prime_euclid_numbers.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1
-- Credit: @romanturtle3126
-- H1 := ∀ (t : ℕ), t % 2 = 0 → 7 < t → t ≤ 8 → ∃ N : ℕ, t ≤     ((range N).filter fun n => Euclid n < (Euclid n).minFac ^ 3).card

open Finset EuclidNumbers

lemma oma_np5 : Nat.nth Nat.Prime 5 = 13 := by
  have hc : Nat.count Nat.Prime 13 = 5 := by norm_num [Nat.count_succ]
  have h := Nat.nth_count (p := Nat.Prime) (n := 13) (by norm_num)
  rwa [hc] at h

lemma oma_np6 : Nat.nth Nat.Prime 6 = 17 := by
  have hc : Nat.count Nat.Prime 17 = 6 := by norm_num [Nat.count_succ]
  have h := Nat.nth_count (p := Nat.Prime) (n := 17) (by norm_num)
  rwa [hc] at h

lemma oma_np7 : Nat.nth Nat.Prime 7 = 19 := by
  have hc : Nat.count Nat.Prime 19 = 7 := by norm_num [Nat.count_succ]
  have h := Nat.nth_count (p := Nat.Prime) (n := 19) (by norm_num)
  rwa [hc] at h

lemma oma_euclid_val (n : ℕ) (hn : n ≤ 8) :
    Euclid n = [2, 3, 7, 31, 211, 2311, 30031, 510511, 9699691].getD n 0 := by
  interval_cases n <;>
    simp [Euclid, Finset.prod_range_succ, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
      Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven,
      oma_np5, oma_np6, oma_np7]

theorem OMA.solution : OMA.R_EuclidNumbers_infinite_prime_euclid_numbers_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_EuclidNumbers_infinite_prime_euclid_numbers_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1
  intro t ht h7 h8
  have ht8 : t = 8 := by omega
  subst ht8
  refine ⟨9, ?_⟩
  have key : ({0, 1, 2, 3, 4, 5, 6, 8} : Finset ℕ) ⊆
      (range 9).filter (fun n => Euclid n < (Euclid n).minFac ^ 3) := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rw [Finset.mem_filter, Finset.mem_range]
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by rw [oma_euclid_val _ (by norm_num)]; norm_num⟩
  calc 8 = ({0, 1, 2, 3, 4, 5, 6, 8} : Finset ℕ).card := by decide
    _ ≤ _ := Finset.card_le_card key

