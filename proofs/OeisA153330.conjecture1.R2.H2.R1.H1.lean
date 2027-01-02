import OMAReductions.R_OeisA153330_conjecture1_R2_H2_R1
import Mathlib

/-! Collatz density estimates. -/

open Finset OeisA153330
open scoped Classical

theorem OMA.solution : OMA.R_OeisA153330_conjecture1_R2_H2_R1.H1 := by
  intro i
  have aux (j : ℕ) : collatzStep^[2] (6*j+5) = 9*j+8 := by
    simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,collatzStep]
    split_ifs <;> omega
  have a : collatzStep^[2] (4*i+3) = 6*i+5 := by
    simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,collatzStep]
    split_ifs <;> omega
  have b : collatzStep^[2] (16*i+13) = 24*i+20 := by
    simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,collatzStep]
    split_ifs <;> omega
  have c : collatzStep^[2] (24*i+20) = 6*i+5 := by
    simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,collatzStep]
    split_ifs <;> omega
  constructor
  · rw [show 4 = 2+2 by rfl,Function.iterate_add_apply,a,aux]
  · rw [show 6 = (2+2)+2 by rfl,Function.iterate_add_apply,b,Function.iterate_add_apply,c,aux]
