import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R3_H2_R1_H1_R1

/-!
# Finite shortcut certificates for E13

The E13 table and the shortcut map are those of @vcheckk's reduction
(open-math-agents PR #433219). The same length works for every residue:
at most eight of the first thirteen inputs are odd, and 3^8 ≤ 2^13.
-/

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R3_H2_R1_H1_R1.H2 := by
  unfold OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R3_H2_R1_H1_R1.H2
  intro T E13
  have bound : ∀ r ∈ E13,
      ((Finset.range 13).filter fun i => T^[i] r % 2 = 1).card ≤ 8 := by
    decide +kernel +revert
  intro r hr
  exact ⟨13, by decide, le_rfl,
    (Nat.pow_le_pow_right (by decide : 0 < 3) (bound r hr)).trans (by decide)⟩
