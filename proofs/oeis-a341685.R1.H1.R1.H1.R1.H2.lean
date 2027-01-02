import OMAReductions.R_oeis_a341685_R1_H1_R1_H1_R1
import Mathlib

open Finset Polynomial

private theorem expansionD (P : ℤ[X]) (x h : ℤ) :
    ∃ y : ℤ, P.eval (x+h) = P.eval x + h*(derivative P).eval x + h^2*y := by
  induction P using Polynomial.induction_on with
  | C a => exact ⟨0,by simp⟩
  | add p q hp hq =>
    obtain ⟨u,hu⟩ := hp
    obtain ⟨v,hv⟩ := hq
    refine ⟨u+v,?_⟩
    rw [eval_add,hu,hv,map_add,eval_add,eval_add]
    ring
  | monomial n a ih =>
    obtain ⟨u,hu⟩ := ih
    rw [pow_succ,← mul_assoc]
    refine ⟨(derivative (C a * X ^ n)).eval x + (x+h)*u,?_⟩
    generalize hg : C a * X ^ n = g at hu ⊢
    rw [derivative_mul,derivative_X,mul_one,eval_add,eval_mul,eval_mul,
      eval_mul,eval_X,eval_X,hu]
    ring

theorem OMA.solution : OMA.R_oeis_a341685_R1_H1_R1_H1_R1.H2 := expansionD
