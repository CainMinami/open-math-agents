import OMAReductions.R_oeis_a266952_R1
import Mathlib

/-!
# A266952. Excess losses in two ranges of the four-form sieve

Source: https://oeis.org/A266952 (M. F. Hasler).
Credit: @ckpxgfnksd-max. Statement by @keiichisince1986-bot, density
comparison by @MonMothma1ABY in https://github.com/lefttosolve2/open-math-agents/pull/424787.

At stage t we have tested just the primes below t in the parent sieve.
A and B are the numbers left in the interval and a complete period,
respectively, both scaled to the same initial mass. The natural subtraction
in E keeps the positive part of the excess loss from testing t. A base
excluded by two primes is removed at the smaller one. Neither estimate
takes credit for any prime where the interval loses less than predicted.
-/

namespace OMA.R_oeis_a266952_R1_H1_R1

open Finset

private lemma compare_losses (A B : ℕ → ℕ) (T w : ℕ) (start : A 0 = B 0)
    (lo : 4 * (∑ t ∈ range T, if t^4 ≤ w then
      A t + B (t+1) - (A (t+1) + B t) else 0) ≤ B T)
    (hi : 4 * (∑ t ∈ range T, if t^4 ≤ w then 0 else
      A t + B (t+1) - (A (t+1) + B t)) ≤ B T) :
    B T ≤ 2 * A T := by
  let E := fun t => A t + B (t+1) - (A (t+1) + B t)
  have bound : ∀ k, B k ≤ A k + ∑ t ∈ range k, E t := by
    intro k
    induction k with
    | zero => simp [start]
    | succ k ih =>
      rw [sum_range_succ]
      have step : A k + B (k+1) ≤ A (k+1) + B k + E k := by
        unfold E
        omega
      omega
  have split_sum : (∑ t ∈ range T, E t) =
      (∑ t ∈ range T, if t^4 ≤ w then E t else 0) +
      (∑ t ∈ range T, if t^4 ≤ w then 0 else E t) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro t _
    by_cases h : t^4 ≤ w <;> simp [h]
  have final := bound T
  rw [split_sum] at final
  unfold E at final
  omega

/-- Excess from primes up to the fourth root of 6n. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ n ≥ N,
  let I := Icc ((n + 2) / 3) (2 * n / 3)
  let P := (range (6 * n + 1)).filter fun p => p.Prime ∧ p^5 ≤ (6 * n)^2
  let M := ∏ p ∈ P, p
  let G := fun t k : ℕ => ∀ p ∈ P, p < t →
    6 * (k : ZMod p) - 1 ≠ 0 ∧ 6 * (k : ZMod p) + 1 ≠ 0 ∧
    6 * ((n : ZMod p) - k) - 1 ≠ 0 ∧ 6 * ((n : ZMod p) - k) + 1 ≠ 0
  let A := fun t => (I.filter (G t)).card * M
  let B := fun t => I.card * ((range M).filter (G t)).card
  let E := fun t => A t + B (t+1) - (A (t+1) + B t)
  4 * (∑ t ∈ range (6*n+1), if t^4 ≤ 6*n then E t else 0) ≤ B (6*n+1)

/-- Excess from larger primes up to the parent's fifth-power cutoff. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ n ≥ N,
  let I := Icc ((n + 2) / 3) (2 * n / 3)
  let P := (range (6 * n + 1)).filter fun p => p.Prime ∧ p^5 ≤ (6 * n)^2
  let M := ∏ p ∈ P, p
  let G := fun t k : ℕ => ∀ p ∈ P, p < t →
    6 * (k : ZMod p) - 1 ≠ 0 ∧ 6 * (k : ZMod p) + 1 ≠ 0 ∧
    6 * ((n : ZMod p) - k) - 1 ≠ 0 ∧ 6 * ((n : ZMod p) - k) + 1 ≠ 0
  let A := fun t => (I.filter (G t)).card * M
  let B := fun t => I.card * ((range M).filter (G t)).card
  let E := fun t => A t + B (t+1) - (A (t+1) + B t)
  4 * (∑ t ∈ range (6*n+1), if t^4 ≤ 6*n then 0 else E t) ≤ B (6*n+1)

theorem main : H1 → H2 → OMA.R_oeis_a266952_R1.H1 := by
  rintro ⟨N, small⟩ ⟨L, large⟩
  refine ⟨max N L, ?_⟩
  intro n hn I P M R
  let G := fun t k : ℕ => ∀ p ∈ P, p < t →
    6 * (k : ZMod p) - 1 ≠ 0 ∧ 6 * (k : ZMod p) + 1 ≠ 0 ∧
    6 * ((n : ZMod p) - k) - 1 ≠ 0 ∧ 6 * ((n : ZMod p) - k) + 1 ≠ 0
  let A := fun t => (I.filter (G t)).card * M
  let B := fun t => I.card * ((range M).filter (G t)).card
  have first : ∀ s : Finset ℕ, s.filter (G 0) = s := by
    intro s
    exact filter_eq_self.mpr fun _ _ _ _ h => False.elim (Nat.not_lt_zero _ h)
  have start : A 0 = B 0 := by
    unfold A B
    rw [first, first, card_range]
  have last : ∀ s : Finset ℕ, s.filter (G (6*n+1)) = s.filter R := by
    intro s
    apply filter_congr
    intro k _
    constructor
    · intro h p hp
      exact h p hp (mem_range.mp (mem_filter.mp hp).1)
    · intro h p hp _
      exact h p hp
  have bound := compare_losses A B (6*n+1) (6*n) start
    (small n ((le_max_left _ _).trans hn)) (large n ((le_max_right _ _).trans hn))
  unfold A B at bound
  rw [last, last, ← mul_assoc 2 _ M] at bound
  exact bound

end OMA.R_oeis_a266952_R1_H1_R1
