import OMAReductions.R_oeis_a281789_R1_H3_R1_H3_R1
import Mathlib

open OMA.S_oeis_a281789

theorem OMA.solution : OMA.R_oeis_a281789_R1_H3_R1_H3_R1.H3 := by
  intro D M K R dp small poly s
  have lt : M < 2*D*R := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le R)
    linarith only [poly,Nat.mul_lt_mul_of_pos_left small dp]
  let z := 2*D*R-M
  have e : z+M=2*D*R := Nat.sub_add_cancel lt.le
  have sqr : z^2+4*D^2*K=M^2 := by
    have ee : (z+M)^2=(2*D*R)^2 := congrArg (fun x : ℕ => x^2) e
    have em : (z+M)*M=2*D*R*M := congrArg (fun x : ℕ => x*M) e
    have ep : 4*D*(D*(R^2+K))=4*D*(M*R) := congrArg (fun x : ℕ => 4*D*x) poly
    linarith only [ee,em,ep]
  have se : s=z := by
    unfold s
    rw [← sqr,Nat.add_sub_cancel,sq z,Nat.sqrt_eq]
  rw [se]
  refine ⟨sqr,?_⟩
  rw [add_comm M z,e,Nat.mul_div_cancel_left _ (by positivity)]
