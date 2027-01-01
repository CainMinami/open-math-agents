import OMAReductions.R_oeis_a133857_c2_R2
import Mathlib

open OMA.S_oeis_a133857_c2

theorem OMA.solution : OMA.R_oeis_a133857_c2_R2.H3 := by
  intro q gt qp odd
  let : Fact q.Prime := ⟨qp⟩
  have pow := pow_orderOf_eq_one (18 : ZMod q)
  obtain ⟨m,hm⟩ := odd
  rw [hm] at pow
  apply (ZMod.exists_sq_eq_two_iff (by omega : q ≠ 2)).mp
  refine ⟨6 * (18 : ZMod q)^m,?_⟩
  calc
    _ = 2 * (18 : ZMod q)^(2*m+1) := by rw [pow,mul_one]
    _ = _ := by rw [pow_succ,Nat.mul_comm 2 m,pow_mul];ring
