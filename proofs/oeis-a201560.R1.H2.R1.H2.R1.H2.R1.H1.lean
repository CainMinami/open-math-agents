import OMAReductions.R_oeis_a201560_R1_H2_R1_H2_R1_H2_R1

/-!
Proof written by Claude Code (Claude Opus) agents.

The hypotheses are contradictory: n ≤ 11 < 10 ^ 2 gives Nat.log 10 n < 2, while the step
assumes 30000000 ≤ Nat.log 10 n.
-/

theorem OMA.solution : OMA.R_oeis_a201560_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _ _ _ _ _ _ _ _ _ hlog
  have h : Nat.log 10 n < 2 := Nat.log_lt_of_lt_pow (by omega) (by omega)
  omega
