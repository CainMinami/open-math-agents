import OMAReductions.R_oeis_a300286_R1_H1_R1
import Mathlib

/-! Multiply the one-step inequalities and cancel the common scale. -/

open OMA.S_oeis_a300286 Function Finset

theorem drift300 : ∀ (z w : ℕ → ℕ),
    (∀ i, 2^100 * (z (i+1))^100 ≤ 2^(w i) * (z i)^100) →
    ∀ k : ℕ, (∑ i ∈ range k, w i) ≤ 100*k → z k ≤ z 0 := by
  intro z w h
  have aux (k : ℕ) : 2^(100*k) * (z k)^100 ≤
      2^(∑ i ∈ range k, w i) * (z 0)^100 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, pow_add, sum_range_succ, pow_add]
      calc
        _ = 2^(100*k) * (2^100 * (z (k+1))^100) := by rw [mul_assoc]
        _ ≤ 2^(100*k) * (2^(w k) * (z k)^100) := Nat.mul_le_mul_left _ (h k)
        _ = 2^(w k) * (2^(100*k) * (z k)^100) := mul_left_comm _ _ _
        _ ≤ 2^(w k) * (2^(∑ i ∈ range k, w i) * (z 0)^100) := Nat.mul_le_mul_left _ ih
        _ = _ := by ring
  intro k hk
  have hp : z k ^ 100 ≤ z 0 ^ 100 := Nat.le_of_mul_le_mul_left
    ((aux k).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hk)))
    (by positivity)
  exact le_of_not_gt (fun hg => hp.not_gt (Nat.pow_lt_pow_left hg (by decide)))

theorem OMA.solution : OMA.R_oeis_a300286_R1_H1_R1.H2 := drift300
