import OMAReductions.R_OeisA153330_conjecture1_R2_H2_R1
import Mathlib

/-! Collatz density estimates. -/

open Finset OeisA153330
open scoped Classical

theorem OMA.solution : OMA.R_OeisA153330_conjecture1_R2_H2_R1.H3 := by
  intro S G C recursion good
  have aux (n : ℕ) : 51*n ≤ 100*S n + 100000*(C+1) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases small : n ≤ 1000*(C+1)
      · omega
      have half := ih (n/2) (by omega)
      have a := good (n/4)
      have b := good (n/16)
      have step := recursion n
      omega
  refine ⟨200000*(C+1), ?_⟩
  intro n hn
  have := aux n
  omega
