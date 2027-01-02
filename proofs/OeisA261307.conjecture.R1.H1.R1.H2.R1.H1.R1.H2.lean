import OMAReductions.R_OeisA261307_conjecture_R1_H1_R1_H2_R1_H1_R1
import Mathlib

open Finset OeisA261307
open OMA.R_OeisA261307_conjecture_R1_H1_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_OeisA261307_conjecture_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro g d q C l n hc hn hd hs
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [Ico_self, sum_empty, filter_empty, add_zero]
    have := hd l
    omega
  | succ n hn ih =>
    specialize ih (fun j hj => hs j (mem_Ico.mpr
      ⟨(mem_Ico.mp hj).1, Nat.lt_succ_of_lt (mem_Ico.mp hj).2⟩))
    have hh := hs n (mem_Ico.mpr ⟨hn,Nat.lt_succ_self n⟩)
    rw [sum_Ico_succ_top hn, sum_filter, sum_Ico_succ_top hn]
    rw [sum_filter] at ih
    by_cases hu : g n = 1
    · specialize hh hu
      simp only [hu, one_pow, if_neg (not_lt_of_ge hc), ne_eq, not_true_eq_false,
        if_false, add_zero]
      simp only [ne_eq] at ih
      omega
    · rw [if_pos hu]
      have := hd (n+1)
      omega
