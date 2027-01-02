import OMAReductions.R_oeis_a230219_R2_H3_R1
import Mathlib

open Finset ZMod

private theorem expand_integrand {M : ℕ} [NeZero M] (A B : Finset ℕ) (T k : ZMod M) :
    stdAddChar (T * k) * (∑ p ∈ A, stdAddChar (-((p : ZMod M) * k))) ^ 2 *
        (∑ r ∈ B, stdAddChar (-((r : ZMod M) * k))) =
      ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ B, stdAddChar ((T - ((p + q + r : ℕ) : ZMod M)) * k) := by
  calc
    _ = ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ B,
        stdAddChar (T * k) * stdAddChar (-((p : ZMod M) * k)) *
          stdAddChar (-((q : ZMod M) * k)) * stdAddChar (-((r : ZMod M) * k)) := by
      simp only [pow_two, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p hp
      apply Finset.sum_congr rfl
      intro q hq
      apply Finset.sum_congr rfl
      intro r hr
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      push_cast
      ring

theorem OMA.solution : OMA.R_oeis_a230219_R2_H3_R1.H1 := by
  intro M inst T A B F
  have hreorder : (∑ k : ZMod M, ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ B,
      stdAddChar (((T : ZMod M) - ((p + q + r : ℕ) : ZMod M)) * k)) =
        ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ B, ∑ k : ZMod M,
          stdAddChar (((T : ZMod M) - ((p + q + r : ℕ) : ZMod M)) * k) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q hq
    rw [Finset.sum_comm]
  unfold F
  simp only [expand_integrand, hreorder]
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro r hr
  simpa only [mul_comm, sub_eq_zero, eq_comm, ZMod.card, Nat.cast_ite, Nat.cast_zero] using
    AddChar.sum_mulShift ((T : ZMod M) - ((p + q + r : ℕ) : ZMod M))
      (ZMod.isPrimitive_stdAddChar M)
