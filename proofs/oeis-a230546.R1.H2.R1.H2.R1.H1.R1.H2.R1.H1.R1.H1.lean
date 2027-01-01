import OMAReductions.R_oeis_a230546_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
# Integer square-root check for the Pell equation
-/



private theorem isolated : ∀ k < 301, 150 < k →
    (Nat.sqrt (2*k^2-1))^2 = 2*k^2-1 → k = 169 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a230546_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro k p lo hi he
  apply isolated k (by omega) lo
  rw [show 2*k^2-1 = p^2 by omega]
  simp [sq]
