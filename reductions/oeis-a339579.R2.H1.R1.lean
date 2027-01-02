import OMAReductions.R_oeis_a339579_R2
import Mathlib

/-!
For A339579, separate the number of rough rows from the distribution
of the first entry. The latter is a ratio of sums over a dyadic band
of prefix lengths. It need not hold separately at every prefix.

Source https://oeis.org/A339579. Statement by @Interne52105110.
The row filter and sign_of_rough are from #427190 by @MonMothma1ABY.
Formalized with OpenAI Codex (GPT-6).
-/

namespace OMA.R_oeis_a339579_R2_H1_R1
open Finset
open scoped Classical

/-- Arbitrarily many rows before testing the first entry for primality. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → Even k →
  let R := fun X : ℕ => (Icc 4 X).filter fun n =>
    ∀ i < k, n * 2^i - 1 < (n * 2^i - 1).minFac^3
  ∀ b : ℕ, ∃ Y : ℕ, b < (R Y).card

/-- At most three sevenths of the accumulated row count has composite head. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → Even k →
  let R := fun X : ℕ => (Icc 4 X).filter fun n =>
    ∀ i < k, n * 2^i - 1 < (n * 2^i - 1).minFac^3
  let C := fun X => ((R X).filter fun n => ¬ (n-1).Prime).card
  ∃ M : ℕ, ∀ T ≥ M,
    7*(∑ X ∈ Ico T (2*T), C X) ≤ 3*(∑ X ∈ Ico T (2*T), (R X).card)

lemma signed_card (s : Finset ℕ)
    (hs : ∀ n ∈ s, 4 ≤ n ∧ n-1 < (n-1).minFac^3) :
    (∑ n ∈ s, -((-1 : ℤ)^(n-1).primeFactorsList.length)) =
      (s.card : ℤ) - 2*((s.filter fun n => ¬ (n-1).Prime).card : ℤ) := by
  have count : ((s.filter fun n => ¬ (n-1).Prime).card : ℤ) =
      ∑ n ∈ s, if ¬ (n-1).Prime then (1 : ℤ) else 0 := by
    rw [card_filter, Nat.cast_sum]
    apply sum_congr rfl
    intro n _
    by_cases h : (n-1).Prime <;> simp [h]
  calc
    _ = ∑ n ∈ s, ((1 : ℤ) - 2*(if ¬ (n-1).Prime then 1 else 0)) := by
      apply sum_congr rfl
      intro n hn
      obtain ⟨lo, rough⟩ := hs n hn
      rw [OMA.R_oeis_a339579_R2.sign_of_rough (m := n-1) (by omega) rough]
      by_cases h : (n-1).Prime <;> simp [h]
    _ = _ := by
      rw [sum_sub_distrib, ← mul_sum, ← count]
      simp

theorem main : H1 → H2 → OMA.R_oeis_a339579_R2.H1 := by
  intro growth average k hk even
  let R := fun X : ℕ => (Icc 4 X).filter fun n =>
    ∀ i < k, n * 2^i - 1 < (n * 2^i - 1).minFac^3
  let C := fun X => ((R X).filter fun n => ¬ (n-1).Prime).card
  intro _ _ _ b
  obtain ⟨Y, large⟩ := growth k hk even (7*b.toNat)
  obtain ⟨M, ratio⟩ := average k hk even
  let T := Y+M+1
  have bound : 7*(∑ X ∈ Ico T (2*T), C X) ≤
      3*(∑ X ∈ Ico T (2*T), (R X).card) := ratio T (by unfold T; omega)
  rw [mul_sum, mul_sum] at bound
  have band : (Ico T (2*T)).Nonempty :=
    ⟨T, mem_Ico.mpr ⟨le_rfl, by unfold T; omega⟩⟩
  obtain ⟨X, hX, hx⟩ := exists_le_of_sum_le band bound
  have sub : R Y ⊆ R X := by
    intro n hn
    obtain ⟨hi, h⟩ := mem_filter.mp hn
    have le := (mem_Ico.mp hX).1
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hi).1,
      (mem_Icc.mp hi).2.trans (by unfold T at le; omega)⟩, h⟩
  have many : 7*b.toNat < (R X).card := lt_of_lt_of_le large (card_le_card sub)
  have row (n : ℕ) (hn : n ∈ R X) : 4 ≤ n ∧ n-1 < (n-1).minFac^3 := by
    obtain ⟨hi, h⟩ := mem_filter.mp hn
    exact ⟨(mem_Icc.mp hi).1, by simpa using h 0 (by omega)⟩
  refine ⟨X, ?_⟩
  change b < ∑ n ∈ R X, -((-1 : ℤ)^(n * 2^0 - 1).primeFactorsList.length)
  simp only [pow_zero, mul_one]
  rw [signed_card (R X) row]
  change b < ((R X).card : ℤ) - 2*(C X : ℤ)
  omega

end OMA.R_oeis_a339579_R2_H1_R1
