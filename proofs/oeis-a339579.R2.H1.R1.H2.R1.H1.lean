import OMAReductions.R_oeis_a339579_R2_H1_R1_H2_R1
import Mathlib

open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius

theorem OMA.solution : OMA.R_oeis_a339579_R2_H1_R1_H2_R1.H1 := by
  intro T P inst
  let S := (Icc 4 (2*T)).filter P
  have counts (X : ℕ) (hx : X ∈ Ico T (2*T)) :
      ((Icc 4 X).filter P).card = ∑ n ∈ S, if n ≤ X then 1 else 0 := by
    have upper := (mem_Ico.mp hx).2
    have eq : (Icc 4 X).filter P = S.filter (fun n => n ≤ X) := by
      ext n
      simp only [S,mem_filter,mem_Icc]
      grind
    rw [eq,card_filter]
  rw [sum_congr rfl counts,sum_comm]
  apply sum_congr rfl
  intro n _
  have eq : (Ico T (2*T)).filter (fun x => n ≤ x) = Ico (max T n) (2*T) := by
    ext x
    simp only [mem_filter,mem_Ico,max_le_iff]
    tauto
  rw [← card_filter,eq,Nat.card_Ico]
