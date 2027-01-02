import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (636, 1272] at k = 954.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ, 636 < k → k ≤ 954 → ∃ D : ℕ, ∀ M : ℕ, ∃ X ≥ M, ∃ S : Finset ℕ,
    X < D * S.card ∧ ∀ n ∈ S, n < X ∧ k < n ∧ n.descFactorial (k+1) ∣ n.centralBinom

def H2 : Prop :=
  ∀ k : ℕ, 954 < k → k ≤ 1272 → ∃ D : ℕ, ∀ M : ℕ, ∃ X ≥ M, ∃ S : Finset ℕ,
    X < D * S.card ∧ ∀ n ∈ S, n < X ∧ k < n ∧ n.descFactorial (k+1) ∣ n.centralBinom

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 954
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
