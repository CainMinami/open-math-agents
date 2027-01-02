import OMAReductions.R_oeis_a345453_R1_H1_R1_H1_R1_H2_R1
import Mathlib

open Finset OMA.S_oeis_a345453 OMA.R_oeis_a345453_R1_H1_R1
open scoped Classical

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_oeis_a345453_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro A B L r hr pos cmp minor
  let P (i : ℕ) := 0 < B i ∧ A i ≤ B i
  have ex : ∃ i, P i := ⟨r,lt_of_lt_of_le pos cmp,cmp⟩
  let s := Nat.find ex
  have hs : P s := Nat.find_spec ex
  have pass (j : ℕ) (hj : j < L) (sj : s ≤ j) (act : 0 < A j + B j) : P j := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases e : j = s
      · rwa [e]
      let T := (Ico s j).filter fun i => 0 < A i + B i
      have ne : T.Nonempty :=
        ⟨s,mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl,by omega⟩,by have := hs.1; omega⟩⟩
      let i := T.max' ne
      obtain ⟨hi,ai⟩ := mem_filter.mp (show i ∈ T from T.max'_mem ne)
      obtain ⟨si,ij⟩ := mem_Ico.mp hi
      obtain ⟨bi,ab⟩ := ih i ij (by omega) si ai
      have gap (l : ℕ) (il : i < l) (lj : l < j) : A l+B l = 0 := by
        by_contra! bad
        exact (not_le_of_gt il) (T.le_max' l (mem_filter.mpr
          ⟨mem_Ico.mpr ⟨by omega,lj⟩,by omega⟩))
      have bound := (minor i j ij hj ai act gap).trans (Nat.mul_le_mul_right (B j) ab)
      have le := Nat.le_of_mul_le_mul_left bound bi
      exact ⟨by omega,le⟩
  refine ⟨s,Nat.find_min' ex (show P r from ⟨lt_of_lt_of_le pos cmp,cmp⟩),?_⟩
  intro j hj
  constructor
  · intro h
    by_contra! lt
    exact Nat.find_min ex h ⟨by omega,lt.le⟩
  · intro h
    by_cases a : 0 < A j + B j
    · exact (pass j hj h a).2
    · omega
