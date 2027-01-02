import OMAReductions.R_oeis_a164338_R2_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
Idea: 10 < n <= 20 and n % 9 = 0 force n = 18.  The first iterates of the RATS map at 18 are
18 -> 99 -> 189 -> 117 -> 288 -> 117 (each step computed in the kernel after rewriting
List.mergeSort to List.insertionSort), so (rats^[3]) 18 = 117 = (rats^[5]) 18 and injectivity of
j |-> (rats^[j]) 18 would give 3 = 5.
-/

open OMA.S_oeis_a164338

lemma rats_succ_step (n : ℕ) : rats n = Nat.ofDigits 10
    (List.insertionSort (fun a b : ℕ => b ≤ a)
      (Nat.digits 10 (n + Nat.ofDigits 10 (Nat.digits 10 n).reverse))) := by
  simp only [OMA.S_oeis_a164338.rats, List.mergeSort_eq_insertionSort]

theorem OMA.solution : OMA.R_oeis_a164338_R2_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro n h1 h2 hd hpos h9 hinj
  have hn : n = 18 := by omega
  subst hn
  have r18 : rats 18 = 99 := by
    rw [rats_succ_step]; decide +kernel
  have r99 : rats 99 = 189 := by
    rw [rats_succ_step]; decide +kernel
  have r189 : rats 189 = 117 := by
    rw [rats_succ_step]; decide +kernel
  have r117 : rats 117 = 288 := by
    rw [rats_succ_step]; decide +kernel
  have r288 : rats 288 = 117 := by
    rw [rats_succ_step]; decide +kernel
  have e1 : (rats^[3]) 18 = 117 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply,
        show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply, Function.iterate_one]
    rw [r18, r99, r189]
  have e2 : (rats^[5]) 18 = 117 := by
    rw [show (5 : ℕ) = 4 + 1 from rfl, Function.iterate_succ_apply,
        show (4 : ℕ) = 3 + 1 from rfl, Function.iterate_succ_apply,
        show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply,
        show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply, Function.iterate_one]
    rw [r18, r99, r189, r117, r288]
  have h := @hinj 3 5 (by dsimp only; rw [e1, e2])
  omega
