import OMAReductions.R_oeis_a281789_R1_H4_R1_H3_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a281789_R1_H4_R1_H3_R1.H1 := by
  intro v hv x s k r hs hcase eq
  let u := 10*v
  have hfull : k=(x-1)*s := by
    rcases hcase with h | h
    · exfalso
      have hd : k ∣ x^3+1 := h.symm ▸ hs
      let m := x-1
      have hx : x = 300*v^2 := rfl
      have hm : m+1 = x := by
        have h : 0 < x := by rw [hx]; positivity
        unfold m
        omega
      have one : (x : ZMod m) = 1 := by
        rw [← hm, Nat.cast_add, Nat.cast_one, ZMod.natCast_self, zero_add]
      have hu : (3:ZMod m)*u^2 = 1 := by
        rw [show x = 3*u^2 by unfold x u; ring] at one
        push_cast at one
        exact one
      have h6 : (2:ZMod m)*(150*v^2) = 1 := by
        unfold x at one
        push_cast at one
        linear_combination one
      obtain ⟨b,hb⟩ := hd
      have hb' := congrArg (fun t : ℕ => (t : ZMod m)) hb
      push_cast at hb'
      rw [one] at hb'
      let t : ZMod m := b * (150*v^2)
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
    · exact h
  refine ⟨hfull, ?_, ?_⟩
  · have hodd : ¬2 ∣ x^3+1 := by
      have h : x^3 = 2*(13500000*v^6) := by unfold x; ring
      omega
    have ho : ¬ 2 ∣ s := fun h => hodd (dvd_trans h hs)
    have hx : 0 < x := by unfold x; positivity
    have h : (x-1)%3=2 := by unfold x at *; omega
    have t := congrArg (fun n : ℕ => n%3) eq
    change (k*(k^2+3*r^2)+4)%3=4*(x^2)^3%3 at t
    rw [Nat.add_mod, Nat.mul_mod k, Nat.add_mod (k^2), Nat.pow_mod k,
      Nat.mul_mod 3, Nat.mul_mod 4, Nat.pow_mod (x^2), Nat.pow_mod x] at t
    have hx3 : x%3=0 := by unfold x; omega
    have hk : k%3=2 := by
      rcases (show k%3=0 ∨ k%3=1 ∨ k%3=2 by omega) with z|z|z
      · norm_num [hx3,z] at t
      · norm_num [hx3,z] at t
      · exact z
    rw [hfull, Nat.mul_mod, h] at hk
    omega
  · by_contra! hl
    have hx : 299*v^2 ≤ x-1 := by
      have hv2 : 0 < v^2 := by positivity
      unfold x
      omega
    have hk : 149500*v^4 ≤ k := by rw [hfull]; nlinarith only [Nat.mul_le_mul hx hl]
    have cube := Nat.pow_le_pow_left hk 3
    unfold x at eq
    have hv' : 0 < v^12 := by positivity
    nlinarith only [eq,cube,hv',Nat.zero_le (k*r^2)]
