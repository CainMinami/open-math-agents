import OMAReductions.R_OeisA105210_conjecture_disjoint_starting_values_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
Step OeisA105210.conjecture_disjoint_starting_values.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2
Credit: @Nocitule

The hypotheses contradict each other, so there is nothing to prove.
-/

theorem OMA.solution : OMA.R_OeisA105210_conjecture_disjoint_starting_values_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro j k h1 h2 h3
  exfalso
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h3
  omega
