import OMAReductions.R_oeis_a087666_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Propagate a perturbation of the initial state through d steps modulo three. -/

open Finset

theorem OMA.solution : OMA.R_oeis_a087666_R1_H1_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a087666_R1_H1_R1_H2_R1_H2_R1.H1
  intro f d
  induction d with
  | zero => intro a t; simp [Nat.ModEq]
  | succ d ih =>
    intro a t
    let b := a*t + 3 * (t * (a/3) + 3^d*t*t)
    have he : f (a + 3^(d+1)*t) = f a + 3^d*b := by
      have hd : (a + 3^(d+1)*t)/3 = a/3 + 3^d*t := by
        rw [pow_succ', mul_assoc, Nat.add_mul_div_left _ _ (by decide : 0 < 3)]
      change (a + 3^(d+1)*t) * ((a + 3^(d+1)*t)/3) = a * (a/3) + 3^d*b
      rw [hd]
      unfold b
      ring
    have hb : b ≡ a*t [MOD 3] := by
      unfold b Nat.ModEq
      rw [Nat.add_mul_mod_self_left]
    rw [Function.iterate_succ_apply, he, Function.iterate_succ_apply, prod_range_succ']
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    refine (ih (f a) b).trans ?_
    have h := (hb.mul_right (∏ i ∈ range d, f^[i] (f a))).add_left (f^[d] (f a))
    convert h using 1
    ring
