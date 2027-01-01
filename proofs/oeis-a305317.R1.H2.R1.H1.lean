import OMAReductions.R_oeis_a305317_R1_H2_R1
import Mathlib

open OMA.S_oeis_a305317

theorem OMA.solution : OMA.R_oeis_a305317_R1_H2_R1.H1 := by
  intro m x y xy ym h
  obtain ⟨hx,hy,hm,e⟩ := h
  have pm : x*y ≤ m := by
    by_contra! large
    nlinarith [Nat.pow_le_pow_left (xy.trans ym) 2,Nat.pow_le_pow_left ym 2,
      Nat.mul_lt_mul_of_pos_left large hm]
  have xy1 : x+y ≤ x*y+1 := by nlinarith
  have lo : x^2+y^2 ≤ (x*y)^2 + 1 := by
    nlinarith [Nat.pow_le_pow_left xy1 2]
  have ha : (x+y)^2 + m^2 = (3*m+2)*(x*y) := by linarith only [e]
  have diff (a b : ℕ) (l : a ≤ b) : (b-a)^2 + 2*a*b = a^2+b^2 := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [Nat.add_sub_cancel_left]
    ring
  refine ⟨pm,?_,xy1,ha,?_,?_⟩
  · intro h
    by_contra! big
    nlinarith only [e,lo,Nat.mul_le_mul_left (x*y) pm,
      Nat.mul_le_mul_left m big,h]
  · have em : (3*m-2)*(x*y)+2*(x*y) = 3*m*(x*y) := by
      rw [← add_mul,Nat.sub_add_cancel (by omega)]
    linarith only [diff x y xy,e,em]
  · rintro u v uv ⟨_,_,_,f⟩ ep
    have es : (u+v)^2 = (x+y)^2 := by
      linarith only [e,f,ep,congrArg (fun z => z*m) ep]
    have ed : (v-u)^2 = (y-x)^2 := by
      linarith only [diff x y xy,diff u v uv,ep,es]
    have inj (a b : ℕ) (h : a^2 = b^2) : a=b := by
      rcases lt_trichotomy a b with l|l|l
      · nlinarith only [h,l]
      · exact l
      · nlinarith only [h,l]
    have := inj _ _ es
    have := inj _ _ ed
    omega

