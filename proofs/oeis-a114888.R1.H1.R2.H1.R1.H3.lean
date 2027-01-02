import OMAReductions.R_oeis_a114888_R1_H1_R2_H1_R1
import Mathlib

open ArithmeticFunction Finset OMA.S_oeis_a114888
open scoped ArithmeticFunction.sigma

private theorem recoverD (x y q s : ℕ) (hx : 0 < x) (hq : 0 < q) (hs : q < s)
    (he : s*x = q*y) :
    let g := Nat.gcd x y
    let v := x/g
    let u := y/g
    0 < v ∧ v < u ∧ v.Coprime u ∧ ∃ m : ℕ, 0 < m ∧ q = v*m ∧ s = u*m := by
  let g := Nat.gcd x y
  let v := x/g
  let u := y/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left y hx
  have hv : v*g = x := Nat.div_mul_cancel (Nat.gcd_dvd_left x y)
  have hu : u*g = y := Nat.div_mul_cancel (Nat.gcd_dvd_right x y)
  have hv0 : 0 < v := Nat.pos_of_ne_zero (fun h => by rw [h,zero_mul] at hv; omega)
  have hcop : v.Coprime u := Nat.coprime_div_gcd_div_gcd hg
  have hqv : s*v = q*u := by
    apply Nat.eq_of_mul_eq_mul_right hg
    rw [mul_assoc,mul_assoc,hv,hu,he]
  have hdv := hcop.dvd_of_dvd_mul_right (show v ∣ q*u by rw [← hqv]; exact dvd_mul_left _ _)
  obtain ⟨m,hm⟩ := hdv
  have hm0 : 0 < m := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at hm; omega)
  have hsu : s = u*m := by
    apply Nat.eq_of_mul_eq_mul_right hv0
    rw [hqv,hm]
    ring
  have hlt : v < u := by
    by_contra! h
    rw [hm,hsu] at hs
    exact not_le.mpr hs (Nat.mul_le_mul_right _ h)
  exact ⟨hv0,hlt,hcop,m,hm0,hm,hsu⟩

theorem OMA.solution : OMA.R_oeis_a114888_R1_H1_R2_H1_R1.H3 := recoverD
