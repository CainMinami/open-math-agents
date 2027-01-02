import OMAReductions.R_oeis_a273917_R1_H2_R1_H2_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_oeis_a273917_R1_H2_R1_H2_R1.H1 := by
  intro s _ hs avoid d hd
  obtain ⟨e,he⟩ := hd
  have prod : (d%3)*(e%3)%3 = 1 := by rw [← Nat.mul_mod,← he,hs]
  by_contra bad
  have both : d%3 = 2 ∧ e%3 = 2 := by
    have hi := Nat.mod_lt d (by decide : 0 < 3)
    have hj := Nat.mod_lt e (by decide : 0 < 3)
    generalize d%3 = i at *
    generalize e%3 = j at *
    interval_cases i <;> interval_cases j <;> norm_num at *
  rcases le_total d e with h | h
  · apply avoid d (mem_Icc.mpr ⟨by omega,Nat.le_sqrt'.mpr ?_⟩) both.1 ⟨e,he⟩
    rw [he,sq]
    exact Nat.mul_le_mul_left d h
  · apply avoid e (mem_Icc.mpr ⟨by omega,Nat.le_sqrt'.mpr ?_⟩) both.2
      ⟨d,he.trans (Nat.mul_comm d e)⟩
    rw [he,sq]
    exact Nat.mul_le_mul_right e h
