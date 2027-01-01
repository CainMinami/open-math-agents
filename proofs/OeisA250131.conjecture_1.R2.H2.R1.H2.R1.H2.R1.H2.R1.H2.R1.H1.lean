import OMAReductions.R_OeisA250131_conjecture_1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Step OeisA250131.conjecture_1.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1
Credit: @Nocitule

The least prime factor of `x ≤ 2408` cannot be at least `42359`.
-/

theorem OMA.solution : OMA.R_OeisA250131_conjecture_1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro x h1 h2 _ h4 _
  have h5 : x.minFac ≤ x := Nat.minFac_le (by omega)
  exact (by omega : False).elim
