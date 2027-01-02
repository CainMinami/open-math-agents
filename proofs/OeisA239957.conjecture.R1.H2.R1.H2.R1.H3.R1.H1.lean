import OMAReductions.R_OeisA239957_conjecture_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/-! Majorize reciprocal contributions from primes at least seventeen and enumerate the smaller sets. -/

open Finset

set_option maxHeartbeats 900000 in
private theorem small_table :
    ∀ S ∈ ({3,5,7,11,13} : Finset ℕ).powerset, S.card ≤ 4 →
      1 ≤ (∑ q ∈ S, 1/(q:ℚ)) + ((4-S.card : ℕ) : ℚ) / 17 +
        (3/5 : ℚ) * (∏ q ∈ S, (1-1/(q:ℚ))) * (16/17)^(4-S.card) →
      S = {3,5,7,11} ∨ S = {3,5,7,13} := by
  decide +kernel

private theorem range_prod (S : Finset ℕ) (h : ∀ q ∈ S, 3 ≤ q) :
    0 ≤ (∏ q ∈ S, (1-1/(q:ℚ))) ∧ (∏ q ∈ S, (1-1/(q:ℚ))) ≤ 1 := by
  have ha (q : ℕ) (hq : q ∈ S) : 0 ≤ 1-1/(q:ℚ) := by
    have ht : (3:ℚ) ≤ q := by exact_mod_cast h q hq
    exact sub_nonneg.mpr ((div_le_iff₀ (by linarith : (0:ℚ) < q)).mpr (by linarith))
  exact ⟨prod_nonneg ha, prod_le_one ha (fun q _ => sub_le_self _ (by positivity))⟩

private theorem tail_bound (T : Finset ℕ) (hT : ∀ q ∈ T, 17 ≤ q)
    (c : ℚ) (hc : 0 ≤ c) (hc' : c ≤ 1) (k : ℕ) (hk : T.card ≤ k) :
    (∑ q ∈ T, 1/(q:ℚ)) + c * (∏ q ∈ T, (1-1/(q:ℚ))) ≤
      (k:ℚ)/17 + c*(16/17)^k := by
  induction k generalizing T c with
  | zero =>
    have ht := card_eq_zero.mp (by omega : T.card = 0)
    simp [ht]
  | succ k ih =>
    have hmul : 0 ≤ c*(16/17) ∧ c*(16/17) ≤ 1 := by constructor <;> linarith
    rcases T.eq_empty_or_nonempty with h | ⟨q,hq⟩
    · subst T
      have hi := ih ∅ (by simp) _ hmul.1 hmul.2 (by simp)
      simp only [sum_empty, prod_empty, Nat.cast_succ, pow_succ] at hi ⊢
      linarith
    let U := T.erase q
    have hu : ∀ r ∈ U, 17 ≤ r := fun r hr => hT r (mem_erase.mp hr).2
    have hu' : U.card ≤ k := by
      unfold U
      rw [card_erase_of_mem hq]
      omega
    have hi := ih U hu _ hmul.1 hmul.2 hu'
    obtain ⟨ha,hb⟩ := range_prod U (fun r hr => le_trans (by decide) (hu r hr))
    have hq' : (17:ℚ) ≤ q := by exact_mod_cast hT q hq
    have hd : 0 ≤ 1/17-1/(q:ℚ) :=
      sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) hq')
    have hz : 0 ≤ 1-c*(∏ r ∈ U, (1-1/(r:ℚ))) :=
      sub_nonneg.mpr (mul_le_one₀ hc' ha hb)
    rw [← insert_erase hq, sum_insert (notMem_erase _ _), prod_insert (notMem_erase _ _),
      Nat.cast_succ, pow_succ]
    unfold U at hi hz
    linarith only [hi, mul_nonneg hd hz]

theorem OMA.solution : OMA.R_OeisA239957_conjecture_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro Q hQ hc he
  let S := Q.filter (fun q => q < 17)
  let T := Q.filter (fun q => ¬ q < 17)
  have hS : S ⊆ Q := filter_subset _ _
  have hj : Disjoint S T := by
    refine disjoint_left.mpr ?_
    exact fun q hq ht => (mem_filter.mp ht).2 (mem_filter.mp hq).2
  have hu : S ∪ T = Q := filter_union_filter_not_eq _ _
  have hs : S.card ≤ 4 := (card_le_card hS).trans hc
  have hst : S.card + T.card = Q.card := by rw [← card_union_of_disjoint hj, hu]
  have ht : T.card ≤ 4-S.card := by omega
  have hs' : ∀ q ∈ S, 3 ≤ q := by
    intro q hq
    obtain ⟨hpr,hne⟩ := hQ q (hS hq)
    have := hpr.two_le
    omega
  have ht' : ∀ q ∈ T, 17 ≤ q := fun q hq => le_of_not_gt (mem_filter.mp hq).2
  have small : S ∈ ({3,5,7,11,13} : Finset ℕ).powerset := by
    apply mem_powerset.mpr
    intro q hq
    have hlo := hs' q hq
    have hhi := (mem_filter.mp hq).2
    have hpr := (hQ q (hS hq)).1
    have htest : ∀ r ∈ Icc 3 16, Nat.Prime r → r ∈ ({3,5,7,11,13} : Finset ℕ) := by
      decide +kernel
    exact htest q (mem_Icc.mpr ⟨hlo, by omega⟩) hpr
  obtain ⟨ha,hb⟩ := range_prod S hs'
  have htail := tail_bound T ht' (3/5 * ∏ q ∈ S, (1-1/(q:ℚ)))
    (by positivity) (by linarith) _ ht
  rw [← hu, sum_union hj, prod_union hj] at he
  have h := small_table S small hs (by linarith only [htail, he])
  have hcard : S.card = 4 := by rcases h with h | h <;> rw [h] <;> decide
  have hsub := eq_of_subset_of_card_le hS (by omega)
  rwa [← hsub]
