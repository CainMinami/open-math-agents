import OMAReductions.R_oeis_a281789_R1_H4_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a281789_R1_H4_R1_H2_R1.H1 := by
  intro v hv u x k r hd eq
  let m := x-1
  have hx : x = 300*v^2 := by unfold x u; ring
  have hm : m+1 = x := by
    have h : 0 < x := by rw [hx]; positivity
    unfold m
    omega
  have one : (x : ZMod m) = 1 := by
    rw [← hm, Nat.cast_add, Nat.cast_one, ZMod.natCast_self, zero_add]
  have hu : (3:ZMod m)*u^2 = 1 := by
    change ((3*u^2 : ℕ) : ZMod m) = 1 at one
    push_cast at one
    exact one
  have h6 : (6:ZMod m)*(50*v^2) = 1 := by
    rw [hx] at one
    push_cast at one
    linear_combination one
  obtain ⟨b,hb⟩ := hd
  have hb' := congrArg (fun t : ℕ => (t : ZMod m)) hb
  push_cast at hb'
  rw [one] at hb'
  let t : ZMod m := b * (50*v^2)
  have ht : (k:ZMod m)*t = 1 := by
    unfold t
    rw [← mul_assoc, ← hb']
    linear_combination h6
  have he := congrArg (fun t : ℕ => (t : ZMod m)) eq
  push_cast at he
  rw [one] at he
  have h0 : (k:ZMod m)*((k:ZMod m)^2+3*r^2) = 0 := by linear_combination he
  have hn : (k:ZMod m)^2+3*r^2 = 0 := by
    linear_combination t*h0 - ((k:ZMod m)^2+3*r^2)*ht
  have hs : IsSquare (-1 : ZMod m) := by
    refine ⟨3*u*r*t, ?_⟩
    linear_combination -t^2*hn - 3*(r:ZMod m)^2*t^2*hu + ((k:ZMod m)*t+1)*ht
  obtain ⟨i,j,heq⟩ := Nat.eq_sq_add_sq_of_isSquare_mod_neg_one hs
  have res (a : ℕ) : a^2%4=0 ∨ a^2%4=1 := by
    rw [Nat.pow_mod]
    have h := Nat.mod_lt a (by decide : 0 < 4)
    interval_cases a % 4 <;> decide
  have h1 := res i
  have h2 := res j
  omega
