import OMAReductions.R_oeis_a236968_R1_H2_R2_H2_R1_H2_R1
import Mathlib

/-! Counting common divisibility conditions by complete periods. -/

open Finset

theorem OMA.solution : OMA.R_oeis_a236968_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro n d L U A hlu _ha F Q R T
  have periodic (i x : ℕ) : R (i*Q+x) = R x := by
    have he (p : ℕ) (hp : p ∈ A) : (p : ℤ) ∣ F (i*Q+x) ↔ (p : ℤ) ∣ F x := by
      have hd : p ∣ Q := dvd_prod_of_mem _ hp
      have hx : ((i*Q+x : ℕ) : ℤ) ≡ (x : ℤ) [ZMOD (p : ℤ)] := by
        apply Int.natCast_modEq_iff.mpr
        unfold Nat.ModEq
        rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hd i),
          zero_add,Nat.mod_mod]
      have hK := (Int.ModEq.refl (n : ℤ) (n := (p : ℤ))).sub (hx.mul_left d)
      have hF : F (i*Q+x) ≡ F x [ZMOD (p : ℤ)] := by
        exact ((hx.mul ((hK.mul_left 6).sub (Int.ModEq.refl _))).mul
          ((hK.mul_left 6).add (Int.ModEq.refl _))).mul ((Int.ModEq.refl _).sub hx)
      rw [← Int.modEq_zero_iff_dvd,← Int.modEq_zero_iff_dvd]
      exact ⟨fun h => hF.symm.trans h,fun h => hF.trans h⟩
    have hs : (∀ p ∈ A, (p : ℤ) ∣ F (i*Q+x)) ↔ (∀ p ∈ A, (p : ℤ) ∣ F x) :=
      ⟨fun h p hp => (he p hp).mp (h p hp),fun h p hp => (he p hp).mpr (h p hp)⟩
    simp only [R,hs]
  have full (i : ℕ) : (∑ x ∈ range (i*Q), R x) = (i : ℤ) * ∑ x ∈ range Q, R x := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.succ_mul,sum_range_add,ih]
      simp_rw [periodic]
      rw [Nat.cast_succ,add_mul,one_mul]
  have partialSum (M : ℕ) : T M = ∑ x ∈ range M, R x := by
    have he : M / Q * Q + M % Q = M := by rw [mul_comm]; exact Nat.div_add_mod M Q
    conv_rhs => rw [← he,sum_range_add,full]
    simp only [T,periodic]
  rw [partialSum,partialSum,← sum_Ico_eq_sub _ hlu]
  simp only [R,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
