import OMAReductions.R_oeis_a234337_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-! The three allowed bases are below this branch's lower endpoint. -/

theorem OMA.solution : OMA.R_oeis_a234337_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro b lo _ bases
  have upper : b ≤ 4 := by omega
  exact (Nat.not_le_of_lt lo (le_trans upper (by decide))).elim
