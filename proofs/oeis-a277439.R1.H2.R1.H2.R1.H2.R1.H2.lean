import OMAReductions.R_oeis_a277439_R1_H2_R1_H2_R1_H2_R1
import Mathlib

open Finset OMA.S_oeis_a277439 OMA.R_oeis_a277439_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a277439_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro n hn en he t w pt base step
  let : Fact t.Prime := ⟨pt⟩
  have val (j : ℕ) (pj : 0 < j) (bj : 3*j ≤ n+1) :
      w j = padicValRat t (c j) := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases one : j = 1
      · rw [one,c_one,base,padicValRat.one]
      have lo : 2 ≤ j := by omega
      have sub (m : ℕ) (hm : m ≤ j+1) :
          (∑ d ∈ m.properDivisors, w d) = ∑ d ∈ m.properDivisors, padicValRat t (c d) := by
        refine sum_congr rfl fun d h => ?_
        have l := child_lt lo hm h
        exact ih d l (Nat.pos_of_mem_properDivisors h) (by omega)
      rw [step j lo bj,val_recurrence t lo,sub (j+1) le_rfl,sub (j-1) (by omega)]
  have side (m : ℕ) (sm : m = n+1 ∨ m = n-1) :
      (∑ d ∈ m.properDivisors, w d) = ∑ d ∈ m.properDivisors, padicValRat t (c d) := by
    refine sum_congr rfl fun d h => ?_
    obtain ⟨q,hq,e⟩ := (Nat.mem_properDivisors_iff_exists (by omega : m ≠ 0)).1 h
    have q3 : 3 ≤ q := by
      by_contra! small
      rw [show q = 2 by omega] at e
      obtain ⟨k,hk⟩ := en
      omega
    have := Nat.mul_le_mul_left d q3
    apply val d (Nat.pos_of_mem_properDivisors h)
    rw [mul_comm 3 d]
    omega
  rw [side (n+1) (Or.inl rfl),side (n-1) (Or.inr rfl)]
  have v := val_recurrence t (show 2 ≤ n by omega)
  rw [he,padicValRat.of_nat] at v
  omega

