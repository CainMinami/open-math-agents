import OMAStatements.S_oeis_a247485_c2
import Mathlib

namespace K3B

theorem not_summable_nth : ¬ Summable (fun n : ℕ => (1 : ℝ) / (Nat.nth Nat.Prime n : ℝ)) := by
  intro h
  apply not_summable_one_div_on_primes
  have hinj := Nat.nth_injective Nat.infinite_setOfPred_prime
  rw [← hinj.summable_iff]
  · convert h using 1
    funext n
    simp
  · intro x hx
    rw [Nat.range_nth_of_infinite Nat.infinite_setOfPred_prime] at hx
    exact Set.indicator_of_notMem hx _

end K3B

open OMA.S_oeis_a247485_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a247485_c2.main := by
  intro N
  by_contra hcon
  push Not at hcon
  set p : ℕ → ℝ := fun i => (Nat.nth Nat.Prime i : ℝ) with hp
  have hstep : ∀ i, N ≤ i → Real.sqrt (p i) + 1 < Real.sqrt (p (i + 1)) := by
    intro i hi
    have h1 := hcon i hi
    have h2 : (2 * Real.sqrt (p i) + 1) < ((primeGap i : ℤ) : ℝ) := by
      have := Int.lt_floor_add_one (2 * Real.sqrt (p i) + 1)
      have h3 : ((a i : ℤ) : ℝ) + 1 ≤ ((primeGap i : ℤ) : ℝ) := by exact_mod_cast h1
      unfold a at h3
      linarith
    have hg : ((primeGap i : ℤ) : ℝ) = p (i + 1) - p i := by
      simp [primeGap, hp]
    rw [hg] at h2
    have hs0 : 0 ≤ p i := by simp [hp]
    have hsq := Real.sq_sqrt hs0
    have hlt : (Real.sqrt (p i) + 1) ^ 2 < p (i + 1) := by nlinarith
    calc Real.sqrt (p i) + 1 = Real.sqrt ((Real.sqrt (p i) + 1) ^ 2) := by
          rw [Real.sqrt_sq (by positivity)]
      _ < Real.sqrt (p (i + 1)) := Real.sqrt_lt_sqrt (by positivity) hlt
  have hbase : 1 ≤ Real.sqrt (p N) := by
    rw [Real.le_sqrt (by norm_num) (by simp [hp])]
    have := (Nat.prime_nth_prime N).two_le
    simp only [hp]
    have : (2 : ℝ) ≤ (Nat.nth Nat.Prime N : ℝ) := by exact_mod_cast this
    linarith
  have hgrow : ∀ k : ℕ, (k : ℝ) + 1 ≤ Real.sqrt (p (N + k)) := by
    intro k
    induction k with
    | zero => simpa using hbase
    | succ k ih =>
      have := hstep (N + k) (by omega)
      rw [show N + (k + 1) = N + k + 1 by omega]
      push_cast
      linarith
  apply K3B.not_summable_nth
  rw [← summable_nat_add_iff N]
  have hb : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
    have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
    simpa using this
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hb
  · positivity
  · have hk := hgrow k
    rw [show N + k = k + N by omega] at hk
    have hpos : 0 ≤ p (k + N) := by simp [hp]
    have hsq := Real.sq_sqrt hpos
    have h2 : ((k : ℝ) + 1) ^ 2 ≤ p (k + N) := by
      rw [← hsq]; exact pow_le_pow_left₀ (by positivity) hk 2
    exact one_div_le_one_div_of_le (by positivity) h2
