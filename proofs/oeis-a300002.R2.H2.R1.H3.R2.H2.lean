import OMAReductions.R_oeis_a300002_R2_H2_R1_H3_R2
import Mathlib

section
open Finset Polynomial OMA.R_oeis_a300002_R2_H2_R1_H3_R2

namespace InterpB2

private def delta (S : Finset ℕ) (i : ℕ) : ℤ := ∏ j ∈ S.erase i, ((i:ℤ)-j)
private def scale (S : Finset ℕ) : ℤ := S.lcm (delta S)
private def weight (S : Finset ℕ) (i : ℕ) : ℤ := scale S / delta S i
private theorem delta_ne (S : Finset ℕ) (i : ℕ) : delta S i ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro j hj
  have h := (mem_erase.mp hj).1
  omega

private theorem scale_ne (S : Finset ℕ) : scale S ≠ 0 :=
  lcm_ne_zero_iff.mpr fun i _ => delta_ne S i

private theorem cancel_weight {S : Finset ℕ} {i : ℕ} (hi : i ∈ S) :
    weight S i * delta S i = scale S :=
  Int.ediv_mul_cancel (dvd_lcm hi)

private theorem clear_basis {S : Finset ℕ} {i : ℕ} (hi : i ∈ S) (n : ℕ) :
    (weight S i:ℚ) * ∏ j ∈ S.erase i, ((n:ℚ)-j) =
    (scale S:ℚ) * (Lagrange.basis S (fun t => (t:ℚ)) i).eval (n:ℚ) := by
  have h : (weight S i:ℚ) * ∏ j ∈ S.erase i, ((i:ℚ)-j) = (scale S:ℚ) := by
    have e := congrArg (Int.cast (R := ℚ)) (cancel_weight hi)
    simpa [delta] using e
  have d : (∏ j ∈ S.erase i, ((i:ℚ)-j)) ≠ 0 := by
    have t : (delta S i:ℚ) ≠ 0 := by exact_mod_cast delta_ne S i
    simpa [delta] using t
  simp only [Lagrange.basis,Lagrange.basisDivisor,eval_prod,eval_mul,
    eval_sub,eval_X,eval_C,prod_mul_distrib,prod_inv_distrib]
  rw [← h]
  field_simp

end InterpB2

open InterpB2

theorem OMA.solution : OMA.R_oeis_a300002_R2_H2_R1_H3_R2.H2 := by
  intro a y n S ne hit
  change ∑ i ∈ S, weight S i * ((a i:ℤ)-y) * ∏ j ∈ S.erase i, ((n:ℤ)-j) = 0
  let b := fun i => (Lagrange.basis S (fun t => (t:ℚ)) i).eval (n:ℚ)
  have h1 : ∑ i ∈ S, b i = 1 := by
    unfold b
    rw [← eval_finsetSum,Lagrange.sum_basis (fun _ _ _ _ h => Nat.cast_injective h) ne,eval_one]
  rw [Lagrange.interpolate_apply,eval_finsetSum] at hit
  simp only [eval_mul,eval_C] at hit
  apply Int.cast_injective (α := ℚ)
  push_cast
  calc
    _ = ∑ i ∈ S, (scale S:ℚ) * (((a i:ℚ)-y) * b i) := by
      apply sum_congr rfl
      intro i hi
      rw [mul_right_comm,clear_basis hi]
      unfold b
      ring
    _ = 0 := by
      rw [← mul_sum]
      simp_rw [sub_mul]
      rw [sum_sub_distrib,← mul_sum,h1,mul_one]
      change (scale S:ℚ) * ((∑ i ∈ S, (a i:ℚ) * b i) - y) = 0
      rw [show ∑ i ∈ S, (a i:ℚ) * b i = (y:ℚ) from hit,sub_self,mul_zero]

end
