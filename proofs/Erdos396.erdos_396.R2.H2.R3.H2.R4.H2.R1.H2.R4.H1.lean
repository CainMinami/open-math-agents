import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R4
import Mathlib

/-! # Proof of `Erdos396.erdos_396.R2.H2.R3.H2.R4.H2.R1.H2.R4.H1` -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R4.H1 := by
  intro p n i j hp hi hin hd _ h
  obtain ⟨q, hq⟩ := hd
  rw [hq, Nat.mul_div_cancel_left _ hp.pos] at h
  rw [show n = i + p * q by omega, pow_succ', Nat.mod_mul, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hi, Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt hi, zero_add]
  nlinarith [Nat.mul_le_mul_left p h]
