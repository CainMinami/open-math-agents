import OMAReductions.R_oeis_a087666_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-! Recover one additional ternary digit by cancelling a unit. -/

open Finset

theorem OMA.solution : OMA.R_oeis_a087666_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro x y d hx hxy h
  let r := x % 3
  have hfx : 3 * (x * (x / 3)) + x*r = x*x := by
    have h₀ : 3 * (x / 3) + r = x := Nat.div_add_mod x 3
    nlinarith [congrArg (fun a : ℕ => x*a) h₀]
  have hfy : 3 * (y * (y / 3)) + y*r = y*y := by
    have h₀ : 3 * (y / 3) + r = y := by rw [show r = y%3 from hxy]; exact Nat.div_add_mod y 3
    nlinarith [congrArg (fun a : ℕ => y*a) h₀]
  have hle : r ≤ x := Nat.mod_le _ _
  have hc : Nat.Coprime (x + y - r) 3 := by
    apply (Nat.prime_three.coprime_iff_not_dvd.mpr ?_).symm
    unfold r
    omega
  apply Nat.ModEq.cancel_left_of_coprime (hc.pow_right (d+1)).symm
  rw [pow_succ']
  have hm := h.mul_left' 3
  have ex : (x+y-r)*x = 3*(x*(x/3)) + x*y := by
    nlinarith [Nat.sub_add_cancel (show r ≤ x+y by omega),
      congrArg (fun a : ℕ => a*x) (Nat.sub_add_cancel (show r ≤ x+y by omega))]
  have ey : (x+y-r)*y = 3*(y*(y/3)) + x*y := by
    nlinarith [congrArg (fun a : ℕ => a*y) (Nat.sub_add_cancel (show r ≤ x+y by omega))]
  rw [ex,ey]
  exact hm.add_right _
