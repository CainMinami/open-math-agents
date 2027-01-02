import OMAReductions.R_oeis_a069218_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Each averaging step can remove at most one factor of two from the difference. -/

open OMA.S_oeis_a069218 Finset Filter
open OMA.R_oeis_a069218_R2_H2_R1_H2_R1 (primitive step_eq two_clear)
open OMA.R_oeis_a069218_R2_H2_R1 (incr)

theorem OMA.solution : OMA.R_oeis_a069218_R2_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a069218_R2_H2_R1_H2_R1_H2_R1.H1
  intro W x y z hp hz
  have h₁ : (if 6 ∣ (x:ℤ)-y then 1 else 0 : ℕ) ≤ 1 := by split <;> decide
  have h₂ : (if 12 ∣ (x:ℤ)-y then 1 else 0 : ℕ) ≤ 1 := by split <;> decide
  have h₃ : (if 24 ∣ (x:ℤ)-y then 1 else 0 : ℕ) ≤ 1 := by split <;> decide
  have h₄ : (if 48 ∣ (x:ℤ)-y then 1 else 0 : ℕ) ≤ 1 := by split <;> decide
  have h₅ : (if 96 ∣ (x:ℤ)-y then 1 else 0 : ℕ) ≤ 1 := by split <;> decide
  constructor
  · unfold W
    omega
  by_cases he : x%6 = y%6
  · have hf : ¬ (x%3 ≠ y%3 ∧ y%3 = z%3) := by omega
    rw [if_neg hf, if_pos he]
    rw [step, if_neg (two_clear x y hp he).1, if_pos (by omega : 2 ∣ x+y)] at hz
    have hv : (x:ℤ)-y = -2*((y:ℤ)-z) := by omega
    have carry (m : ℤ) :
        (if 2*m ∣ (x:ℤ)-y then 1 else 0 : ℕ) ≤ (if m ∣ (y:ℤ)-z then 1 else 0) := by
      split <;> rename_i h
      · obtain ⟨c,hc⟩ := h
        have heq : m ∣ (y:ℤ)-z := by
          refine ⟨-c,?_⟩
          rw [mul_neg]
          rw [mul_assoc] at hc
          omega
        simp [heq]
      · exact Nat.zero_le _
    have a := carry 6
    have b := carry 12
    have c := carry 24
    have d := carry 48
    simp only [show (2:ℤ)*6=12 by decide, show (2:ℤ)*12=24 by decide,
      show (2:ℤ)*24=48 by decide, show (2:ℤ)*48=96 by decide] at a b c d
    unfold W
    omega
  · have hw : W x y = 0 := by
      have h6 : ¬ 6 ∣ (x:ℤ)-y := by omega
      have h12 : ¬ 12 ∣ (x:ℤ)-y := by omega
      have h24 : ¬ 24 ∣ (x:ℤ)-y := by omega
      have h48 : ¬ 48 ∣ (x:ℤ)-y := by omega
      have h96 : ¬ 96 ∣ (x:ℤ)-y := by omega
      simp [W,h6,h12,h24,h48,h96]
    rw [hw,if_neg he]
    split <;> omega
