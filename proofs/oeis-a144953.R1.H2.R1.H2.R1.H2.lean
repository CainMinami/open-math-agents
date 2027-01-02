import OMAReductions.R_oeis_a144953_R1_H2_R1_H2_R1
import Mathlib

open Finset ArithmeticFunction
open scoped ArithmeticFunction

theorem OMA.solution : OMA.R_oeis_a144953_R1_H2_R1_H2_R1.H2 := by
  intro k hk t ht
  let s := t.filter (fun n => IsPrimePow (n^3+2))
  have keep : (∑ n ∈ s, Λ (n^3+2)) = ∑ n ∈ t, Λ (n^3+2) := by
    apply sum_subset (filter_subset _ _)
    intro n hn hs
    exact vonMangoldt_eq_zero_iff.mpr (fun h => hs (mem_filter.mpr ⟨hn,h⟩))
  rw [← keep]
  have enc (n : ℕ) (hn : n ∈ s) := (ht n (mem_filter.mp hn).1 (mem_filter.mp hn).2).2
  choose! f hf eq using enc
  have card : s.card ≤ 2^(3*k) * (12*k) := by
    have bound : s.card ≤ (range (2^(3*k)) ×ˢ range (12*k)).card := by
      apply card_le_card_of_injOn f (fun n hn => hf n hn)
      intro n hn m hm he
      have h : n^3+2 = m^3+2 := by rw [← eq n hn,he,eq m hm]
      exact Nat.pow_left_injective (by decide : 3 ≠ 0) (Nat.add_right_cancel h)
    simpa only [card_product,card_range] using bound
  have logle (n : ℕ) (hn : n ∈ s) : Λ (n^3+2) ≤ 12*(k:ℝ) := by
    have hl := (ht n (mem_filter.mp hn).1 (mem_filter.mp hn).2).1
    refine vonMangoldt_le_log.trans ?_
    calc
      _ ≤ Real.log ((2:ℝ)^(12*k)) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hl.le)
      _ = (12*(k:ℝ))*Real.log 2 := by rw [Real.log_pow]; push_cast; rfl
      _ ≤ 12*(k:ℝ) := by
        have L : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
        exact mul_le_of_le_one_right (by positivity) L
  have budget : 10000*(12*k)^2 ≤ 2^k := by
    clear * - hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ i hi ih =>
      rw [pow_succ 2 i]
      nlinarith [Nat.mul_le_mul_left i hi]
  have br : 10000*(12*(k:ℝ))^2 ≤ (2:ℝ)^k := by exact_mod_cast budget
  have cr : (s.card:ℝ) ≤ (2:ℝ)^(3*k)*(12*k) := by exact_mod_cast card
  refine (sum_le_card_nsmul s _ _ logle).trans ?_
  rw [nsmul_eq_mul,show 4*k=3*k+k by omega,pow_add]
  calc
    _ ≤ (2:ℝ)^(3*k)*(12*k)*(12*k) := mul_le_mul_of_nonneg_right cr (by positivity)
    _ = (1/10000:ℝ) * (2^(3*k) * (10000*(12*(k:ℝ))^2)) := by ring
    _ ≤ _ := by gcongr
