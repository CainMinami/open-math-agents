import OMAReductions.R_OpenQuantumProblem23_sicPOVMs_R2_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (608, 1216] at d = 912.
-/

namespace OMA.R_OpenQuantumProblem23_sicPOVMs_R2_H2_R1_H2_R1_H2_R1_H1_R1

open OpenQuantumProblem23
open scoped BigOperators

def H1 : Prop :=
  ∀ d : ℕ, 608 < d → d ≤ 912 → d ≠ 8 → HasSICPOVM d

def H2 : Prop :=
  ∀ d : ℕ, 912 < d → d ≤ 1216 → d ≠ 8 → HasSICPOVM d

theorem main : H1 → H2 → OMA.R_OpenQuantumProblem23_sicPOVMs_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 d hlo hhi
  by_cases h : d ≤ 912
  · exact h1 d hlo h
  · exact h2 d (Nat.lt_of_not_ge h) hhi

end OMA.R_OpenQuantumProblem23_sicPOVMs_R2_H2_R1_H2_R1_H2_R1_H1_R1
