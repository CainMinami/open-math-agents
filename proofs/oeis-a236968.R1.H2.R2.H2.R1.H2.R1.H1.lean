import OMAReductions.R_oeis_a236968_R1_H2_R2_H2_R1_H2_R1
import Mathlib

/-! Finite inclusion-exclusion for the small-prime sieve. -/

open Finset

theorem OMA.solution : OMA.R_oeis_a236968_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro I P F
  let g := fun x p : ℕ => if (p : ℤ) ∣ F x then (-1 : ℤ) else 0
  have hprod (A : Finset ℕ) (x : ℕ) :
      (∏ p ∈ A, g x p) = if ∀ p ∈ A, (p : ℤ) ∣ F x then (-1 : ℤ)^A.card else 0 := by
    split_ifs with h
    · rw [← prod_const]
      exact prod_congr rfl fun p hp => if_pos (h p hp)
    · push Not at h
      obtain ⟨p,hp,hq⟩ := h
      exact prod_eq_zero hp (if_neg hq)
  have hsum (A : Finset ℕ) :
      (-1 : ℤ)^A.card * ((I.filter fun x => ∀ p ∈ A, (p : ℤ) ∣ F x).card : ℤ) =
      ∑ x ∈ I, ∏ p ∈ A, g x p := by
    simp_rw [hprod, ← sum_filter]
    rw [sum_const,nsmul_eq_mul,mul_comm]
  simp_rw [hsum]
  rw [sum_comm]
  have hfinal (x : ℕ) : (∑ A ∈ P.powerset, ∏ p ∈ A, g x p) =
      if ∀ p ∈ P, ¬ (p : ℤ) ∣ F x then (1 : ℤ) else 0 := by
    rw [← prod_one_add]
    split_ifs with h
    · exact prod_eq_one fun p hp => by simp [g,h p hp]
    · push Not at h
      obtain ⟨p,hp,hq⟩ := h
      exact prod_eq_zero hp (by simp [g,hq])
  simp_rw [hfinal,← sum_filter]
  simp
