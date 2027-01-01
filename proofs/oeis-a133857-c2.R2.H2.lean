import OMAReductions.R_oeis_a133857_c2_R2
import Mathlib

open OMA.S_oeis_a133857_c2 OMA.R_oeis_a133857_c2_R2

theorem OMA.solution : OMA.R_oeis_a133857_c2_R2.H2 := by
  intro p q large pp qp dvd
  let : Fact p.Prime := ⟨pp⟩
  let : Fact q.Prime := ⟨qp⟩
  have z : (↑(repunit p) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr dvd
  have pow : (18 : ZMod q)^p = 1 := by
    have h := congrArg (fun v : ℕ => (v : ZMod q)) (rep_mul p)
    push_cast at h
    rw [z,zero_mul,zero_add] at h
    exact h.symm
  have ne : (18 : ZMod q) ≠ 1 := by
    intro one
    have z17 : (17:ZMod q)=0 := by
      exact add_right_cancel (show (17:ZMod q)+1=0+1 by rw [zero_add]; exact (show (17:ZMod q)+1=18 by norm_num).trans one)
    have d17 : q ∣ 17 := (ZMod.natCast_eq_zero_iff 17 q).mp (by simpa using z17)
    have dz : q ∣ p := by
      rw [rep_eq_sum] at z
      push_cast at z
      simp [one] at z
      exact (ZMod.natCast_eq_zero_iff _ _).mp z
    have := Nat.le_of_dvd (by decide : 0 < 17) d17
    have := qp.two_le
    rcases pp.eq_one_or_self_of_dvd q dz with h | h <;> omega
  have order := orderOf_eq_prime pow ne
  refine ⟨?_,order⟩
  have hn : (18 : ZMod q) ≠ 0 := by
    intro h
    rw [h,zero_pow pp.ne_zero] at pow
    exact zero_ne_one pow
  have d : p ∣ q-1 := by
    rw [← order]
    exact orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one hn)
  have := Nat.le_of_dvd (by have := qp.two_le;omega : 0 < q-1) d
  omega
