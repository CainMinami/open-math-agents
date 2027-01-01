import OMAReductions.R_Kurepa_kurepa_conjecture_variants_gcd_R1_H2_R1_H2_R1
import Mathlib

/-!
# One endpoint for the left factorial

A block stores its consecutive product and the sum of proper prefix
products. Composition doubles the block length. A common divisor at
a smaller index persists to the endpoint, where the gcd is two.
-/

open Kurepa

private def tree : ℕ → ℕ → ℕ × ℕ
  | 0, a => (a+1, 1)
  | k+1, a =>
    let l := tree k a
    let r := tree k (a + 2^k)
    (l.1 * r.1, l.2 + l.1 * r.2)

private lemma tree_spec (k a : ℕ) :
    (a + 2^k).factorial = a.factorial * (tree k a).1 ∧
    left_factorial (a + 2^k) = left_factorial a + a.factorial * (tree k a).2 := by
  induction k generalizing a with
  | zero =>
    simp [tree, Nat.factorial_succ, left_factorial, Finset.sum_range_succ, mul_comm]
  | succ k ih =>
    have e := ih a
    have h := ih (a+2^k)
    rw [pow_succ, mul_two, ← Nat.add_assoc, tree]
    constructor
    · rw [h.1, e.1]
      exact mul_assoc _ _ _
    · rw [h.2, e.1, e.2]
      dsimp
      ring

private lemma transfer (n m : ℕ) (pos : 0 < n) (le : n ≤ m)
    (h : n ∣ left_factorial n) : n ∣ left_factorial m := by
  induction m, le using Nat.le_induction with
  | base => exact h
  | succ m le ih =>
    simpa only [left_factorial, Finset.sum_range_succ] using
      (show n ∣ left_factorial m + m.factorial from dvd_add ih (Nat.dvd_factorial pos le))

private lemma endpoint (k : ℕ) (test : (tree k 0).1.gcd (tree k 0).2 = 2) :
    Nat.gcd (2^k).factorial (left_factorial (2^k)) = 2 := by
  have h := tree_spec k 0
  have zero : left_factorial 0 = 0 := by simp [left_factorial]
  simp only [Nat.zero_add,Nat.factorial_zero,one_mul,zero] at h
  rw [h.1,h.2,test]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma check_end : (tree 17 0).1.gcd (tree 17 0).2 = 2 := by
  decide +kernel

theorem OMA.solution : OMA.R_Kurepa_kurepa_conjecture_variants_gcd_R1_H2_R1_H2_R1.H1 := by
  intro p lo hi hp h
  have le : p ≤ 2^17 := by omega
  have pos := hp.pos
  have hd := transfer p _ pos le (Nat.dvd_of_mod_eq_zero h)
  have hm := Nat.dvd_gcd (Nat.dvd_factorial pos le) hd
  rw [endpoint 17 check_end] at hm
  have := Nat.le_of_dvd (by decide : 0 < 2) hm
  omega
