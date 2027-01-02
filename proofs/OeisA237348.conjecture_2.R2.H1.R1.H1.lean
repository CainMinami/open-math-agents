import OMAReductions.R_OeisA237348_conjecture_2_R2_H1_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_OeisA237348_conjecture_2_R2_H1_R1.H1 := by
  intro k
  by_cases hk : k = 0
  · subst k
    decide
  let x := (k+1) * 2^k
  let s := (Nat.primesLE x).filter (fun p => 2^k < p)
  have hsmall : Nat.primesLE x ⊆ range (2^k + 1) ∪ s := by
    intro p hp
    by_cases h : 2^k < p
    · exact mem_union_right _ (mem_filter.mpr ⟨hp, h⟩)
    · exact mem_union_left _ (mem_range.mpr (by omega))
  have hp : 2 ^ (k * s.card) ≤ (2 : ℕ) ^ (2*x) := by
    calc
      _ = ∏ _p ∈ s, (2 : ℕ)^k := by rw [prod_const, pow_mul]
      _ ≤ ∏ p ∈ s, p := prod_le_prod' (fun p h => (mem_filter.mp h).2.le)
      _ ≤ ∏ p ∈ Nat.primesLE x, p := prod_le_prod_of_subset_of_one_le'
        (filter_subset _ _) (fun p hp _ => (Nat.prime_of_mem_primesLE hp).one_lt.le)
      _ ≤ 4^x := primorial_le_four_pow x
      _ = _ := by rw [pow_mul (2 : ℕ) 2 x]; rfl
  have hexp := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hp
  have hs : s.card ≤ 4*2^k := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < k by omega)
    exact hexp.trans (by dsimp [x]; nlinarith [Nat.mul_le_mul_right (2^k) (show 1 ≤ k by omega)])
  have ht := (card_le_card hsmall).trans (card_union_le _ _)
  rw [Nat.primesLE_card_eq_primeCounting, card_range] at ht
  have hpow : 0 < (2:ℕ)^k := by positivity
  change Nat.primeCounting x ≤ _
  omega
