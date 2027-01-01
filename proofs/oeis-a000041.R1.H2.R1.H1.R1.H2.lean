import OMAReductions.R_oeis_a000041_R1_H2_R1_H1_R1
import Mathlib

/-! An increasing path can restart below a fixed bound, double at most, or use the sum of earlier weights while under a fixed threshold. -/

open Finset

theorem OMA.solution : OMA.R_oeis_a000041_R1_H2_R1_H1_R1.H2 := by
  intro w B T
  let C := B + (range T).sup w
  have hseed : ∀ i, B ≤ C * 2 ^ i := by
    intro i
    exact (show B ≤ C from Nat.le_add_right _ _).trans
      (Nat.le_mul_of_pos_right C (by positivity))
  refine ⟨C, ?_⟩
  intro M f hinc hinit hstep i
  induction i with
  | zero =>
    intro _
    exact hinit.trans (hseed 0)
  | succ i ih =>
    intro hi
    rcases hstep i hi with h | h | ⟨hlow, hg⟩
    · exact h.trans (hseed _)
    · rw [pow_succ, ← mul_assoc]
      have hb := ih (by omega)
      omega
    · have hu : ∀ j ∈ range (i+1), w (f j) ≤ C := by
        intro j hj
        have hji : j ≤ i := Nat.le_of_lt_succ (mem_range.mp hj)
        have hjf : f j ≤ f i := by
          rcases hji.eq_or_lt with rfl | h
          · exact le_rfl
          · exact (hinc j i h (by omega)).le
        exact (Finset.le_sup (f := w) (mem_range.mpr (hjf.trans_lt hlow))).trans
          (Nat.le_add_left _ _)
      calc
        f (i+1) ≤ ∑ j ∈ range (i+1), w (f j) := hg
        _ ≤ ∑ _j ∈ range (i+1), C := sum_le_sum hu
        _ = C * (i+1) := by rw [sum_const, card_range, smul_eq_mul, mul_comm]
        _ ≤ C * 2 ^ (i+1) := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
