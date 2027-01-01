import OMAReductions.R_oeis_a251239_c2_R1
import Mathlib

/-!
# The first four primes of the Yellowstone permutation

Check each proposed term against all smaller candidates using both
gcd conditions. The definition of Y uses a row with three extra entries.
-/

open OMA.S_oeis_a251239_c2

private def ok (L : List ℕ) (m : ℕ) : Prop :=
  m ∉ L ∧ Nat.gcd (L.getLastD 0) m = 1 ∧ 1 < Nat.gcd (L.dropLast.getLastD 0) m

private instance (L : List ℕ) (m : ℕ) : Decidable (ok L m) := by
  unfold ok
  infer_instance

private lemma step (L : List ℕ) (m : ℕ) (h : ok L m) (lt : ∀ x < m, ¬ ok L x) :
    OMA.S_oeis_a251239_c2.next L = m := by
  change sInf {x | ok L x} = m
  apply le_antisymm (Nat.sInf_le h)
  exact le_of_not_gt fun bad => lt _ bad (Nat.sInf_mem (show {x | ok L x}.Nonempty from ⟨m,h⟩))

private lemma r0 : rowList 0 = [1,2,3] := by rw [rowList]

private lemma r1 : rowList 1 = [1,2,3,4] := by
  rw [rowList, r0, step [1,2,3] 4 (by decide +kernel) (by decide +kernel)]
  rfl

private lemma r2 : rowList 2 = [1,2,3,4,9] := by
  rw [rowList, r1, step [1,2,3,4] 9 (by decide +kernel) (by decide +kernel)]
  rfl

private lemma r3 : rowList 3 = [1,2,3,4,9,8] := by
  rw [rowList, r2, step [1,2,3,4,9] 8 (by decide +kernel) (by decide +kernel)]
  rfl

private lemma r4 : rowList 4 = [1,2,3,4,9,8,15] := by
  rw [rowList, r3, step [1,2,3,4,9,8] 15 (by decide +kernel) (by decide +kernel)]
  rfl

private lemma r5 : rowList 5 = [1,2,3,4,9,8,15,14] := by
  rw [rowList, r4, step [1,2,3,4,9,8,15] 14 (by decide +kernel) (by decide +kernel)]
  rfl

private lemma r6 : rowList 6 = [1,2,3,4,9,8,15,14,5] := by
  rw [rowList, r5, step [1,2,3,4,9,8,15,14] 5 (by decide +kernel) (by decide +kernel)]
  rfl

private lemma r7 : rowList 7 = [1,2,3,4,9,8,15,14,5,6] := by
  rw [rowList, r6, step [1,2,3,4,9,8,15,14,5] 6 (by decide +kernel) (by decide +kernel)]
  rfl

private lemma r8 : rowList 8 = [1,2,3,4,9,8,15,14,5,6,25] := by
  rw [rowList, r7, step [1,2,3,4,9,8,15,14,5,6] 25 (by decide +kernel) (by decide +kernel)]
  rfl

private lemma r9 : rowList 9 = [1,2,3,4,9,8,15,14,5,6,25,12] := by
  rw [rowList, r8, step [1,2,3,4,9,8,15,14,5,6,25] 12 (by decide +kernel) (by decide +kernel)]
  rfl

private lemma r10 : rowList 10 = [1,2,3,4,9,8,15,14,5,6,25,12,35] := by
  rw [rowList, r9, step [1,2,3,4,9,8,15,14,5,6,25,12] 35 (by decide +kernel) (by decide +kernel)]
  rfl

private lemma r11 : rowList 11 = [1,2,3,4,9,8,15,14,5,6,25,12,35,16] := by
  rw [rowList, r10, step [1,2,3,4,9,8,15,14,5,6,25,12,35] 16 (by decide +kernel) (by decide +kernel)]
  rfl

private lemma r12 : rowList 12 = [1,2,3,4,9,8,15,14,5,6,25,12,35,16,7] := by
  rw [rowList, r11, step [1,2,3,4,9,8,15,14,5,6,25,12,35,16] 7 (by decide +kernel) (by decide +kernel)]
  rfl

private lemma r13 : rowList 13 = [1,2,3,4,9,8,15,14,5,6,25,12,35,16,7,10] := by
  rw [rowList, r12, step [1,2,3,4,9,8,15,14,5,6,25,12,35,16,7] 10 (by decide +kernel) (by decide +kernel)]
  rfl

private lemma r14 : rowList 14 = [1,2,3,4,9,8,15,14,5,6,25,12,35,16,7,10,21] := by
  rw [rowList, r13, step [1,2,3,4,9,8,15,14,5,6,25,12,35,16,7,10] 21 (by decide +kernel) (by decide +kernel)]
  rfl

private lemma r15 : rowList 15 = [1,2,3,4,9,8,15,14,5,6,25,12,35,16,7,10,21,20] := by
  rw [rowList, r14, step [1,2,3,4,9,8,15,14,5,6,25,12,35,16,7,10,21] 20 (by decide +kernel) (by decide +kernel)]
  rfl

theorem OMA.solution : OMA.R_oeis_a251239_c2_R1.H1 := by
  unfold OMA.R_oeis_a251239_c2_R1.H1 Y
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [r1]; decide +kernel
  · rw [r2]; decide +kernel
  · rw [r3]; decide +kernel
  · rw [r9]; decide +kernel
  · rw [r15]; decide +kernel
  intro i lo hi
  interval_cases i
  · rw [r1]; decide +kernel
  · rw [r2]; decide +kernel
  · rw [r3]; decide +kernel
  · rw [r4]; decide +kernel
  · rw [r5]; decide +kernel
  · rw [r6]; decide +kernel
  · rw [r7]; decide +kernel
  · rw [r8]; decide +kernel
  · rw [r9]; decide +kernel
  · rw [r10]; decide +kernel
  · rw [r11]; decide +kernel
  · rw [r12]; decide +kernel
  · rw [r13]; decide +kernel
  · rw [r14]; decide +kernel
  · rw [r15]; decide +kernel
