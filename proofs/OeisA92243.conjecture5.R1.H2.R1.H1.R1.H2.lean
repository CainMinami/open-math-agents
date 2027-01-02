import OMAReductions.R_OeisA92243_conjecture5_R1_H2_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_OeisA92243_conjecture5_R1_H2_R1_H1_R1.H2 := by
  intro x y z a b c N hxy hyz hx hy hz
  have hba : b < a := by
    by_contra! h
    have hle := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ h)
    omega
  have hdouble := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show b+1+1 ≤ a+1 by omega)
  rw [pow_succ 2 (b+1)] at hdouble
  have hpos : 0 < (2:ℕ)^(c+1) := by positivity
  omega
