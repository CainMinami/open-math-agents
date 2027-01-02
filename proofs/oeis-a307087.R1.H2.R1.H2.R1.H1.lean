import OMAReductions.R_oeis_a307087_R1_H2_R1_H2_R1
import Mathlib

open OMA.S_oeis_a307087 Filter Finset

theorem OMA.solution : OMA.R_oeis_a307087_R1_H2_R1_H2_R1.H1 := by
  intro a b ha hb
  have rem (x : ℕ) (hx : a^2 ≤ x) :
      (a*x) % (a+x+1) + a^2 = x+1 := by
    have h : a*x = (x+1-a^2) + (a+x+1)*(a-1) := by
      apply (add_left_inj (a^2)).mp
      rw [add_right_comm, Nat.sub_add_cancel (by omega)]
      have e : a-1+1 = a := Nat.sub_add_cancel ha
      nlinarith [congrArg (fun k => (a+x+1)*k) e]
    rw [h,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : x+1-a^2 < a+x+1)]
    omega
  let r := a*b % (a+b+1)
  have hr : r+a^2=b+1 := rem b (by omega)
  change r+a^2=b+1 ∧ r*a%(r+a+1)+a^2=r+1
  rw [mul_comm r a,add_comm r a]
  exact ⟨hr,rem r (by omega)⟩
