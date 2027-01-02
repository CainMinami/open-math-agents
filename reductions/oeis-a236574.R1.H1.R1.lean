import OMAReductions.R_oeis_a236574_R1
import Mathlib

/-!
# A236574. A third-order sieve for the first congruence condition

Source: https://oeis.org/A236574 (Zhi-Wei Sun).
Credit: @ckpxgfnksd-max. Statement by @niclorusso, first reduction
by @MonMothma1ABY in https://github.com/lefttosolve2/open-math-agents/pull/424834.

Write q for the p-th prime. In a dyadic block of prime indices, remove
hits up to the fourth root of q. Let k count the remaining prime moduli
that hit up to the square root of q, regardless of how many roots or
orientations give the hit. The third Bonferroni bound separates pairs
from singles and triples. The constants 9/10 and 19/10 differ by one
because every index contributes one empty subset.
-/

namespace OMA.R_oeis_a236574_R1_H1_R1

open OMA.S_oeis_a236574 Finset
open scoped Classical

private lemma zero_of_moments (A : Finset ℕ) (k : ℕ → ℕ)
    (pairs : 9 * A.card ≤ 10 * ∑ p ∈ A, (k p).choose 2)
    (odd : 10 * (∑ p ∈ A, (k p + (k p).choose 3)) < 19 * A.card) :
    ∃ p ∈ A, k p = 0 := by
  by_contra! h
  have bound : A.card + (∑ p ∈ A, (k p).choose 2) ≤
      ∑ p ∈ A, (k p + (k p).choose 3) := by
    have ones : (∑ _p ∈ A, (1 : ℕ)) = A.card := by simp
    rw [← ones, ← sum_add_distrib]
    apply sum_le_sum
    intro p hp
    cases hj : k p with
    | zero => exact (h p hp hj).elim
    | succ j =>
      rw [Nat.choose_succ_succ j 1, Nat.choose_succ_succ j 2, Nat.choose_one_right,
        show Nat.succ 1 = 2 from rfl, show Nat.succ 2 = 3 from rfl]
      omega
  omega

/-- Eventual lower bound for unordered pairs of distinct hitting moduli. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ n ≥ N,
  let hit := fun p l : ℕ => l.Prime ∧ ∃ t : ZMod l, t ^ 3 = 2 ∧
    ((prime p : ZMod l) + t * p = 0 ∨ (p : ZMod l) + t * prime p = 0)
  let A := (Ioc n (2*n)).filter fun p => p.Prime ∧
    ¬ ∃ l : ℕ, l^4 ≤ prime p ∧ hit p l
  let k := fun p => ((range (prime p + 1)).filter fun l =>
    prime p < l^4 ∧ l^2 ≤ prime p ∧ hit p l).card
  9 * A.card ≤ 10 * ∑ p ∈ A, (k p).choose 2

/-- Cofinal strict upper bound for singles and unordered triples. -/
def H2 : Prop :=
  ∀ m : ℕ, ∃ n ≥ m,
  let hit := fun p l : ℕ => l.Prime ∧ ∃ t : ZMod l, t ^ 3 = 2 ∧
    ((prime p : ZMod l) + t * p = 0 ∨ (p : ZMod l) + t * prime p = 0)
  let A := (Ioc n (2*n)).filter fun p => p.Prime ∧
    ¬ ∃ l : ℕ, l^4 ≤ prime p ∧ hit p l
  let k := fun p => ((range (prime p + 1)).filter fun l =>
    prime p < l^4 ∧ l^2 ≤ prime p ∧ hit p l).card
  10 * (∑ p ∈ A, (k p + (k p).choose 3)) < 19 * A.card

theorem main : H1 → H2 → OMA.R_oeis_a236574_R1.H1 := by
  rintro ⟨N, pairs⟩ odd
  unfold OMA.R_oeis_a236574_R1.H1
  intro finite
  obtain ⟨B, bound⟩ := finite.bddAbove
  obtain ⟨n, hn, ho⟩ := odd (max N B)
  let hit := fun p l : ℕ => l.Prime ∧ ∃ t : ZMod l, t ^ 3 = 2 ∧
    ((prime p : ZMod l) + t * p = 0 ∨ (p : ZMod l) + t * prime p = 0)
  let A := (Ioc n (2*n)).filter fun p => p.Prime ∧
    ¬ ∃ l : ℕ, l^4 ≤ prime p ∧ hit p l
  let k := fun p => ((range (prime p + 1)).filter fun l =>
    prime p < l^4 ∧ l^2 ≤ prime p ∧ hit p l).card
  obtain ⟨p, hp, zero⟩ := zero_of_moments A k (pairs n ((le_max_left _ _).trans hn)) ho
  obtain ⟨mem, prime_p, small⟩ := mem_filter.mp hp
  have big : B < p := lt_of_le_of_lt ((le_max_right _ _).trans hn) (mem_Ioc.mp mem).1
  apply (not_le_of_gt big)
  apply bound
  refine ⟨prime_p, ?_⟩
  rintro ⟨l, hl, hsq, root⟩
  have hits : hit p l := ⟨hl, root⟩
  have above : prime p < l^4 := lt_of_not_ge fun le => small ⟨l, le, hits⟩
  have lt : l < prime p + 1 := by nlinarith [hl.two_le]
  have pos : 0 < k p := by
    unfold k
    exact card_pos.mpr ⟨l, mem_filter.mpr ⟨mem_range.mpr lt, above, hsq, hits⟩⟩
  omega

end OMA.R_oeis_a236574_R1_H1_R1
