import OMAReductions.R_oeis_a087792_R1_H3_R1_H1_R1
import Mathlib

/-! Translate the rational ceiling iteration to an integer division step. -/

open OMA.S_oeis_a087792 Finset

theorem OMA.solution : OMA.R_oeis_a087792_R1_H3_R1_H1_R1.H1 := by
  intro k
  rw [Function.iterate_succ_apply']
  rw [show S (S^[k] 1) = (4/3 : ℚ) * (⌈S^[k] 1⌉ : ℚ) by rfl]
  let z : ℤ := ⌈S^[k] 1⌉
  let t : ℤ := ⌈(4/3 : ℚ) * z⌉
  have hl : 4 * z ≤ 3 * t := by
    have h := Int.le_ceil ((4/3 : ℚ) * z)
    change (4/3 : ℚ) * z ≤ (t : ℚ) at h
    exact_mod_cast (show (4:ℚ) * z ≤ 3 * t by linarith)
  have hu : 3 * t < 4 * z + 3 := by
    have h := Int.ceil_lt_add_one ((4/3 : ℚ) * z)
    change (t : ℚ) < (4/3 : ℚ) * z + 1 at h
    exact_mod_cast (show (3:ℚ) * t < 4 * z + 3 by linarith)
  change 4 * (z + 2) = 3 * (t + 2) + (z + 2) % 3
  omega
