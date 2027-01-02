import OMAReductions.R_oeis_a357595_R1_H2_R2_H1_R1
import Mathlib

open Finset OMA.S_oeis_a357595 OMA.R_oeis_a357595_R1

private theorem piD : ∀ c : ℕ, ∃ M : ℕ, ∀ N ≥ M,
    c * N.sqrt < ((Icc 2 N).filter Nat.Prime).card := by
  intro c
  let B := 8*(c+1)+1
  refine ⟨(B*B)*(B*B),?_⟩
  intro N hN
  let s := N.sqrt
  let u := s.sqrt
  have hu : B ≤ u := Nat.le_sqrt.mpr (Nat.le_sqrt.mpr hN)
  have hs : u*u ≤ s := Nat.sqrt_le s
  have hn : s*s ≤ N := Nat.sqrt_le N
  have hbig : 8*(c+1) < u := hu
  have hu1 : 1 < u := by omega
  have hs1 : 1 < s := by nlinarith
  have hn1 : (1:ℝ) < N := by exact_mod_cast (show 1 < N by nlinarith)
  have hbound : N+1 ≤ (u+1)^4 := by
    have h₁ : N+1 ≤ (s+1)*(s+1) := Nat.lt_succ_sqrt N
    have h₂ : s+1 ≤ (u+1)*(u+1) := Nat.lt_succ_sqrt s
    exact (h₁.trans (Nat.mul_le_mul h₂ h₂)).trans_eq (by ring)
  have hlog : Real.log ((N:ℝ)+1) ≤ 4*(u:ℝ) := by
    have h := Real.log_le_log (by positivity : (0:ℝ) < (N:ℝ)+1)
      (show (N:ℝ)+1 ≤ ((u:ℝ)+1)^4 by exact_mod_cast hbound)
    rw [Real.log_pow] at h
    push_cast at h
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < (u:ℝ)+1)]
  have hsml : (c*s+1)*(8*u) < N := by
    calc
      _ ≤ ((c+1)*s)*(8*u) := Nat.mul_le_mul_right _ (by nlinarith)
      _ = s*(8*(c+1)*u) := by ring
      _ < s*(u*u) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hbig
        (by omega)) (by omega)
      _ ≤ s*s := Nat.mul_le_mul_left _ hs
      _ ≤ N := hn
  have hπ : c*s < N.primeCounting := by
    have hh : ((c:ℝ)*s+1)*(8*u) < N := by exact_mod_cast hsml
    have h' := (Real.log_le_log (by linarith : (0:ℝ) < N)
      (by linarith : (N:ℝ) ≤ (N:ℝ)+1)).trans hlog
    have ht : (c:ℝ)*s < (N.primeCounting:ℝ) := by
      refine lt_of_lt_of_le ?_ (Chebyshev.pi_ge N)
      rw [lt_div_iff₀ (Real.log_pos hn1)]
      have hlo := mul_lt_mul_of_pos_left Real.log_two_gt_d9 (by linarith : (0:ℝ) < N)
      have hi := mul_le_mul_of_nonneg_left h' (by positivity : (0:ℝ) ≤ (c:ℝ)*s)
      linarith
    exact_mod_cast ht
  rw [← Nat.primesLE_card_eq_primeCounting] at hπ
  refine lt_of_lt_of_le hπ (card_le_card ?_)
  intro p hp
  obtain ⟨hle,hr⟩ := Nat.mem_primesLE.mp hp
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hr.two_le,hle⟩,hr⟩

theorem OMA.solution : OMA.R_oeis_a357595_R1_H2_R2_H1_R1.H3 := piD
