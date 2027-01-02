import OMAReductions.R_oeis_a281789_R1_H4_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a281789_R1_H4_R1_H2_R1.H2 := by
  intro u hu x m s r eq
  have hx : m+1 = x := by
    have h : 0 < x := by unfold x; positivity
    unfold m
    omega
  constructor
  · by_contra! hl
    have h1 : 100 ≤ u^2 := by nlinarith
    have hm : 29*u^2 ≤ 10*m := by unfold x at hx; omega
    have bound : 29*u^4 ≤ 2*(m*s) := by
      nlinarith only [Nat.mul_le_mul hm hl]
    have cube := Nat.pow_le_pow_left bound 3
    have he : m*s*((m*s)^2+3*r^2)+4 = 4*(x^2)^3 := by
      rw [mul_assoc, eq, ← hx]
      ring
    unfold x at he
    have hu' : 0 < u^12 := by positivity
    nlinarith only [cube,he,hu',Nat.zero_le (m*s*r^2)]
  · have one : (x : ZMod m) = 1 := by
      rw [← hx, Nat.cast_add, Nat.cast_one, ZMod.natCast_self, zero_add]
    have hu' : (3:ZMod m)*u^2 = 1 := by
      change ((3*u^2 : ℕ) : ZMod m) = 1 at one
      push_cast at one
      exact one
    have he := congrArg (fun t : ℕ => (t : ZMod m)) eq
    push_cast at he
    rw [ZMod.natCast_self, one] at he
    have h : (3:ZMod m)*(s*r^2-8) = 0 := by linear_combination he
    have h' : (s:ZMod m)*r^2-8 = 0 := by
      linear_combination (u:ZMod m)^2*h - ((s:ZMod m)*r^2-8)*hu'
    exact ⟨s*r, by linear_combination -(s:ZMod m)*h'⟩
