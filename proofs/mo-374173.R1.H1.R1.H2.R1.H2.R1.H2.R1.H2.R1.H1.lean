import OMAReductions.R_mo_374173_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Step `mo-374173.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1` (610 < k ≤ 1220).

The base-5 hypotheses force k ∈ {613, 617}: a base-5 digit equal to 1 is forbidden, and
since 625 ≤ k < 1250 would give k / 5^4 % 5 = 1, we have k < 625; for 611 ≤ k ≤ 624 the
digit conditions (no 1, a 2, and a 3 or three 2s) leave only 613 (base 5: 4423) and 617
(4432), checked in the kernel.

Then the two witnesses:
* k = 613: p = 41, r = 2.  Base-41 digits 613 = (39, 14); the product is
  (f 0).choose 39 * (f 1).choose 14, and (f 0).choose 39 ∈ {0, 1, 40} for f 0 < 41,
  while .choose 14 mod 41 never takes 2 or 39 (41 checks).
* k = 617: p = 103, r = 3.  Base-103 digits 617 = (102, 5); (f 0).choose 102 ∈ {0, 1}
  for f 0 < 103 and .choose 5 mod 103 never takes 3 (103 checks).
-/

namespace Aux

open Finset

private lemma prod_range2 {p k : ℕ} (hlog : Nat.log p k = 1) (f : ℕ → ℕ) :
    (∏ i ∈ Finset.range (1 + Nat.log p k), (f i).choose (k / p ^ i % p))
      = (f 0).choose (k % p) * (f 1).choose (k / p % p) := by
  rw [hlog, show 1 + 1 = 2 from rfl, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_zero]
  simp

private lemma log41 : Nat.log 41 613 = 1 := by
  apply Nat.log_eq_of_pow_le_of_lt_pow (b := 41) (m := 1) (n := 613) <;> norm_num

private lemma log103 : Nat.log 103 617 = 1 := by
  apply Nat.log_eq_of_pow_le_of_lt_pow (b := 103) (m := 1) (n := 617) <;> norm_num

private lemma check14 : ∀ b ∈ Finset.range 41,
    (b.choose 14) % 41 ≠ 2 ∧ (40 * b.choose 14) % 41 ≠ 2 := by decide

private lemma check5 : ∀ b ∈ Finset.range 103, (b.choose 5) % 103 ≠ 3 := by decide

private lemma witness613 :
    ∃ p r : ℕ, p.Prime ∧ p ≤ 613 ∧ r < p ∧
      ∀ f : ℕ → ℕ, (∀ i, f i < p) →
        ¬ Nat.ModEq p (∏ i ∈ Finset.range (1 + Nat.log p 613),
            (f i).choose (613 / p ^ i % p)) r := by
  refine ⟨41, 2, by norm_num, by norm_num, by norm_num, ?_⟩
  intro f hf hmod
  rw [prod_range2 log41 f] at hmod
  have h39 : (613 : ℕ) % 41 = 39 := by norm_num
  have h14 : (613 : ℕ) / 41 % 41 = 14 := by norm_num
  rw [h39, h14] at hmod
  have ha : f 0 < 41 := hf 0
  have hb : f 1 < 41 := hf 1
  have hmem := Finset.mem_range.2 hb
  rcases lt_trichotomy (f 0) 39 with hcase | hcase | hcase
  · rw [Nat.choose_eq_zero_of_lt hcase, zero_mul] at hmod
    simp only [Nat.ModEq] at hmod
    norm_num at hmod
  · rw [hcase, Nat.choose_self, one_mul] at hmod
    simp only [Nat.ModEq] at hmod
    norm_num at hmod
    exact (check14 (f 1) hmem).1 hmod
  · have h40 : f 0 = 40 := by omega
    rw [h40] at hmod
    have hc : (40).choose 39 = 40 := by norm_num
    rw [hc] at hmod
    simp only [Nat.ModEq] at hmod
    norm_num at hmod
    exact (check14 (f 1) hmem).2 hmod

private lemma witness617 :
    ∃ p r : ℕ, p.Prime ∧ p ≤ 617 ∧ r < p ∧
      ∀ f : ℕ → ℕ, (∀ i, f i < p) →
        ¬ Nat.ModEq p (∏ i ∈ Finset.range (1 + Nat.log p 617),
            (f i).choose (617 / p ^ i % p)) r := by
  refine ⟨103, 3, by norm_num, by norm_num, by norm_num, ?_⟩
  intro f hf hmod
  rw [prod_range2 log103 f] at hmod
  have h102 : (617 : ℕ) % 103 = 102 := by norm_num
  have h5 : (617 : ℕ) / 103 % 103 = 5 := by norm_num
  rw [h102, h5] at hmod
  have ha : f 0 < 103 := hf 0
  have hb : f 1 < 103 := hf 1
  have hmem := Finset.mem_range.2 hb
  rcases lt_or_eq_of_le (show f 0 ≤ 102 by omega) with hcase | hcase
  · rw [Nat.choose_eq_zero_of_lt hcase, zero_mul] at hmod
    simp only [Nat.ModEq] at hmod
    norm_num at hmod
  · rw [hcase, Nat.choose_self, one_mul] at hmod
    simp only [Nat.ModEq] at hmod
    norm_num at hmod
    exact check5 (f 1) hmem hmod

private lemma small_cases : ∀ k ∈ Finset.Icc 611 624,
    (∀ i ∈ Finset.range 4, k / 5 ^ i % 5 ≠ 1) →
    (∃ i ∈ Finset.range 4, k / 5 ^ i % 5 = 2) →
    ((∃ i ∈ Finset.range 4, k / 5 ^ i % 5 = 3) ∨
      3 ≤ ((Finset.range 4).filter (fun i => k / 5 ^ i % 5 = 2)).card) →
    k = 613 ∨ k = 617 := by decide

end Aux

theorem OMA.solution :
    OMA.R_mo_374173_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k hk610 hk1220 hnot1 hnot2 hprod hno5 h2 hthird
  -- k < 625 : otherwise the base-5 digit at i = 4 is 1
  have hk625 : k < 625 := by
    by_contra hge
    have hge' : 625 ≤ k := by omega
    have hlog : 4 ≤ Nat.log 5 k :=
      Nat.le_log_of_pow_le (by decide : 1 < 5) (by norm_num; omega)
    have hmem : 4 ∈ Finset.range (1 + Nat.log 5 k) := Finset.mem_range.2 (by omega)
    have hne := hno5 4 hmem
    have hpow : (5 : ℕ) ^ 4 = 625 := by norm_num
    have hdiv : k / 5 ^ 4 = 1 := by
      rw [hpow]
      omega
    rw [hdiv] at hne
    norm_num at hne
  have hlog3 : Nat.log 5 k = 3 := by
    apply Nat.log_eq_of_pow_le_of_lt_pow (b := 5) (m := 3) (n := k)
    · norm_num; omega
    · norm_num; omega
  have hrange : Finset.range (1 + Nat.log 5 k) = Finset.range 4 := by rw [hlog3]
  rw [hrange] at hno5 h2 hthird
  have hk := Aux.small_cases k (Finset.mem_Icc.2 ⟨by omega, by omega⟩) hno5 h2 hthird
  rcases hk with rfl | rfl
  · exact Aux.witness613
  · exact Aux.witness617
