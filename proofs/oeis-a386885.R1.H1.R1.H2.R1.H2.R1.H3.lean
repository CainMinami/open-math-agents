import OMAReductions.R_oeis_a386885_R1_H1_R1_H2_R1_H2_R1
import Mathlib

open OMA.S_oeis_a386885 (step)

theorem OMA.solution : OMA.R_oeis_a386885_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro x f a hs h n
  let w := fun i : ℕ => if f^[i] x%2=0 then a else 3*a+i%2
  have bound (i : ℕ) : 2*a*(f (f^[i] x)).natAbs ≤ w i * (f^[i] x).natAbs := by
    let y := f^[i] x
    have hy : a ≤ y.natAbs := h i
    have hsign : y < 0 ↔ i%2=0 := hs i
    change 2*a*(-((if y%2=0 then y else 3*y+1)/2)).natAbs ≤
      (if y%2=0 then a else 3*a+i%2)*y.natAbs
    split
    · have e : 2 * (-(y/2)).natAbs = y.natAbs := by omega
      rw [mul_comm 2 a, mul_assoc, e]
    · have e : 2 * (-((3*y+1)/2)).natAbs ≤ 3*y.natAbs+i%2 := by omega
      nlinarith [Nat.mul_le_mul_left a e, Nat.mul_le_mul_right (i%2) hy]
  induction n with
  | zero => simp [a]
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ, Finset.prod_range_succ]
    change _ ≤ ((∏ i ∈ Finset.range n, w i)*w n)*a
    calc
      _ = (2*a)^n * (2*a*(f (f^[n] x)).natAbs) := by ring
      _ ≤ (2*a)^n * (w n * (f^[n] x).natAbs) := Nat.mul_le_mul_left _ (bound n)
      _ = ((2*a)^n * (f^[n] x).natAbs)*w n := by ring
      _ ≤ _ := by
        have hmul := Nat.mul_le_mul_right (w n) ih
        exact hmul.trans_eq (by unfold w; ring)
