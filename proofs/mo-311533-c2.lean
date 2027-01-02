import OMAStatements.S_mo_311533_c2
import Mathlib

namespace W2M311533
open Finset

/-- The odd binomial coefficients of row `n ≥ 1` sum to `2^(n-1)`. -/
lemma odd_sum (n : ℕ) (hn : n ≠ 0) :
    2 * ∑ k ∈ range (n + 1), (if Odd k then n.choose k else 0) = 2 ^ n := by
  have h1 := Int.alternating_sum_range_choose_of_ne hn
  have h2 : ((∑ m ∈ range (n + 1), n.choose m : ℕ) : ℤ) = 2 ^ n := by
    rw [Nat.sum_range_choose]; push_cast; ring
  have key : ∀ k : ℕ, ((2 * (if Odd k then n.choose k else 0) : ℕ) : ℤ) =
      (n.choose k : ℤ) - (-1) ^ k * (n.choose k : ℤ) := by
    intro k
    rcases Nat.even_or_odd k with h | h
    · have : ¬ Odd k := Nat.not_odd_iff_even.2 h
      simp [this, h.neg_one_pow]
    · simp [h, h.neg_one_pow]; ring
  have : ((2 * ∑ k ∈ range (n + 1), (if Odd k then n.choose k else 0) : ℕ) : ℤ) = 2 ^ n := by
    rw [Finset.mul_sum, Nat.cast_sum]
    simp_rw [key]
    rw [Finset.sum_sub_distrib, h1]
    push_cast at h2
    rw [h2]; ring
  exact_mod_cast this

lemma mono (n m : ℕ) : ∀ j, m + j ≤ n / 2 → n.choose m ≤ n.choose (m + j) := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro h
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

end W2M311533

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_311533_c2.main := by
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · have hodd := W2M311533.odd_sum n (by omega)
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hS : OMA.S_mo_311533_c2.S n =
        ∑ k ∈ range (n + 1), (if k.Prime then n.choose k else 0) := by
      unfold OMA.S_mo_311533_c2.S; rw [Finset.sum_filter]
    have h1 : ∑ k ∈ range (n + 1), (if k = 1 then n.choose k else 0) = n := by
      rw [Finset.sum_ite_eq' (range (n + 1)) 1 (fun k => n.choose k)]
      simp [show 1 < n + 1 by omega]
    have h2 : ∑ k ∈ range (n + 1), (if k = 2 then n.choose k else 0) = n.choose 2 := by
      rw [Finset.sum_ite_eq' (range (n + 1)) 2 (fun k => n.choose k)]
      split_ifs with h
      · rfl
      · simp at h; rw [Nat.choose_eq_zero_of_lt (by omega)]
    have hle : ∑ k ∈ range (n + 1), ((if k.Prime then n.choose k else 0) +
        (if k = 1 then n.choose k else 0)) ≤ ∑ k ∈ range (n + 1), ((if k = 2 then n.choose k else 0) +
        (if Odd k then n.choose k else 0)) := by
      apply Finset.sum_le_sum
      intro k _
      by_cases hk2 : k = 2
      · subst hk2; split_ifs <;> omega
      · by_cases hk1 : k = 1
        · subst hk1; simp [Nat.not_prime_one]
        · simp only [hk1, hk2, if_false, zero_add, add_zero]
          split_ifs with hp ho
          · rfl
          · exact absurd (hp.eq_one_or_self_of_dvd 2 (even_iff_two_dvd.1
              (Nat.not_odd_iff_even.1 ho))) (by omega)
          · exact Nat.zero_le _
          · rfl
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h1, h2] at hle
    rw [hS]
    omega
  · set m := n / 4 with hm
    obtain ⟨p, hp, hmp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
    have hpn : p ≤ n / 2 := by omega
    have h := W2M311533.mono n m (p - m) (by omega)
    rw [show m + (p - m) = p by omega] at h
    refine h.trans ?_
    unfold OMA.S_mo_311533_c2.S
    exact Finset.single_le_sum (f := fun k => n.choose k) (fun _ _ => Nat.zero_le _)
      (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hp⟩)
