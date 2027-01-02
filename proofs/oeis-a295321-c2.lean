import OMAStatements.S_oeis_a295321_c2
import Mathlib

-- Source: https://oeis.org/A295321
-- Credit: Wesley Ivan Hurt, OEIS A295321; Colin Barker, recurrence. Completing edition by pankajarm. Original Lean proof by pankajarm, Claude Code. Shortened by faddat, grok, grok-4.7.

open OMA.S_oeis_a295321_c2 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a295321_c2.main := by
  have part1 (n : ℕ) : a n = ∑ i ∈ Icc 1 ((n - 1) / 2), i * (n - i) * ((n - i + 1) % 2) := by
    have hR : ∑ i ∈ Icc 1 ((n - 1) / 2), i * (n - i) * ((n - i + 1) % 2) =
        ∑ i ∈ (Icc 1 ((n - 1) / 2)).filter (fun i => (n - i) % 2 = 0), i * (n - i) := by
      rw [sum_filter]
      refine sum_congr rfl fun i _ => ?_
      rcases Nat.mod_two_eq_zero_or_one (n - i) with h | h
      · rw [if_pos h, show (n - i + 1) % 2 = 1 by omega, mul_one]
      · rw [if_neg (by omega), show (n - i + 1) % 2 = 0 by omega, mul_zero]
    rw [hR]
    unfold a parts2
    refine sum_nbij' (·.1) (fun i => (i, n - i)) ?_ ?_ ?_ ?_ ?_
    · intro t ht; simp only [mem_filter, mem_product, mem_Icc] at ht ⊢; omega
    · intro i hi; simp only [mem_filter, mem_product, mem_Icc] at hi ⊢; omega
    · intro t ht; simp only [mem_filter, mem_product, mem_Icc] at ht; exact Prod.ext rfl (by omega)
    · intro _ _; rfl
    · intro t ht; simp only [mem_filter, mem_product, mem_Icc] at ht; rw [show n - t.1 = t.2 by omega]
  refine ⟨part1, ?_⟩
  let C n := ∑ i ∈ Icc 1 ((n - 1) / 2), (n - i + 1) % 2
  let e n := (n + 3) * ((n + 4) % 2) + 2 * (n + 2) * ((n + 3) % 2)
  have shift (f : ℕ → ℕ) (M : ℕ) :
      ∑ i ∈ Icc 1 (M + 2), f i = f 1 + f 2 + ∑ i ∈ Icc 1 M, f (i + 2) := by
    induction M with
    | zero =>
      rw [show Icc 1 2 = {1, 2} by decide, show Icc 1 0 = ∅ by decide, sum_pair (by decide),
        sum_empty, add_zero]
    | succ M ih =>
      rw [show M + 1 + 2 = M + 2 + 1 by omega, sum_Icc_succ_top (by omega), ih,
        sum_Icc_succ_top (by omega)]
      ring
  have stepC (n : ℕ) (hn : 1 ≤ n) : C (n + 4) = C n + 1 := by
    dsimp [C]
    rw [show (n + 3) / 2 = (n - 1) / 2 + 2 by omega, shift]
    have key : ∀ i ∈ Icc 1 ((n - 1) / 2), (n + 4 - (i + 2) + 1) % 2 = (n - i + 1) % 2 := by
      intro i hi; rw [mem_Icc] at hi; omega
    rw [sum_congr rfl key]
    omega
  have stepF (n : ℕ) (hn : 1 ≤ n) :
      a (n + 4) = a n + (2 * n + 4) * C n + e n := by
    rw [part1, part1]
    dsimp [C, e]
    rw [show (n + 3) / 2 = (n - 1) / 2 + 2 by omega, shift]
    have key : ∀ i ∈ Icc 1 ((n - 1) / 2),
        (i + 2) * (n + 4 - (i + 2)) * ((n + 4 - (i + 2) + 1) % 2) =
          i * (n - i) * ((n - i + 1) % 2) + (2 * n + 4) * ((n - i + 1) % 2) := by
      intro i hi
      rw [mem_Icc] at hi
      obtain ⟨d, hd⟩ : ∃ d, n = i + d := ⟨n - i, by omega⟩
      rw [show n + 4 - (i + 2) = d + 2 by omega, show n - i = d by omega,
        show (d + 2 + 1) % 2 = (d + 1) % 2 by omega, hd]
      ring
    rw [sum_congr rfl key, sum_add_distrib, ← mul_sum, show n + 4 - 1 = n + 3 by omega,
      show n + 4 - 2 = n + 2 by omega]
    ring
  have estep (n : ℕ) : e (n + 8) + e n = 2 * e (n + 4) := by
    dsimp [e]
    rw [show (n + 8 + 4) % 2 = (n + 4) % 2 by omega, show (n + 4 + 4) % 2 = (n + 4) % 2 by omega,
      show (n + 8 + 3) % 2 = (n + 3) % 2 by omega, show (n + 4 + 3) % 2 = (n + 3) % 2 by omega]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 14 := ⟨n - 14, by omega⟩
  rw [show k + 14 - 1 = k + 13 by omega, show k + 14 - 4 = k + 10 by omega,
    show k + 14 - 5 = k + 9 by omega, show k + 14 - 8 = k + 6 by omega,
    show k + 14 - 9 = k + 5 by omega, show k + 14 - 12 = k + 2 by omega,
    show k + 14 - 13 = k + 1 by omega]
  have hA1 := stepF (k + 1) (by omega)
  have hA2 := stepF (k + 5) (by omega)
  have hA3 := stepF (k + 9) (by omega)
  have hB1 := stepF (k + 2) (by omega)
  have hB2 := stepF (k + 6) (by omega)
  have hB3 := stepF (k + 10) (by omega)
  have cA1 := stepC (k + 1) (by omega)
  have cA2 := stepC (k + 5) (by omega)
  have cB1 := stepC (k + 2) (by omega)
  have cB2 := stepC (k + 6) (by omega)
  have eA : (e (k + 9) : ℤ) + e (k + 1) = 2 * e (k + 5) := by exact_mod_cast estep (k + 1)
  have eB : (e (k + 10) : ℤ) + e (k + 2) = 2 * e (k + 6) := by exact_mod_cast estep (k + 2)
  rw [cA2, cA1] at hA3
  rw [cA1] at hA2
  rw [cB2, cB1] at hB3
  rw [cB1] at hB2
  rw [hB3, hB2, hB1, hA3, hA2, hA1]
  push_cast
  linear_combination eB - eA
