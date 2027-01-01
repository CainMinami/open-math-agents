import OMAReductions.R_oeis_a365368_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! In the band `301 < n ≤ 602` the class `n % 81 = 5` is `{329, 410, 491, 572}`, and every one of
these residues lies in the excluded set, so the hypotheses are contradictory. -/

theorem OMA.solution : OMA.R_oeis_a365368_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a365368_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1
  intro n h1 h2 h3 h4
  exfalso
  apply h4
  have hn : n = 329 ∨ n = 410 ∨ n = 491 ∨ n = 572 := by omega
  rcases hn with rfl | rfl | rfl | rfl <;> simp
