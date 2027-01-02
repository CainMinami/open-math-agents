import OMAReductions.R_OeisA210186_conjecture_2_R2_H1_R1
import Mathlib

/-! Primorial band estimates. -/

open Finset

theorem OMA.solution : OMA.R_OeisA210186_conjecture_2_R2_H1_R1.H1 := by
  intro S P h
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p T hp ih =>
    have a := h p (mem_insert_self p T)
    have b (q) (hq : q ∈ T) := h q (mem_insert_of_mem hq)
    have c : p.Coprime (∏ q ∈ T, q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact (Nat.coprime_primes a.1 (b q hq).1).mpr (fun e => hp (e.symm ▸ hq))
    rw [prod_insert hp]
    exact c.mul_dvd_of_dvd_of_dvd a.2 (ih b)
