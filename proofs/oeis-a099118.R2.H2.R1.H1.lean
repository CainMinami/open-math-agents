import OMAReductions.R_oeis_a099118_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a099118_R2_H2_R1.H1 := by
  intro p t hp ht
  have step (x : ℕ) (hx : 0 < x) :
      x.factorial.factorization p = x.factorization p + (x-1).factorial.factorization p := by
    have h := Nat.factorial_succ (x-1)
    rw [Nat.sub_add_cancel hx] at h
    rw [h,Nat.factorization_mul hx.ne' (Nat.factorial_ne_zero _),Finsupp.add_apply]
  have he := Nat.factorization_factorial_mul (n := t) hp
  rw [step (p*t) (Nat.mul_pos hp.pos ht),step t ht,
    Nat.factorization_mul hp.ne_zero ht.ne',Finsupp.add_apply,hp.factorization_self] at he
  omega
