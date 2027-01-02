import OMAReductions.R_Erdos1056_erdos_1056_R1_H3_R1_H2_R1_H3_R1_H2_R1

/-!
Refine H2 at k = 632.
-/

namespace OMA.R_Erdos1056_erdos_1056_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1

open Erdos1056

def H1 : Prop :=
  ∀ k : ℕ, 316 < k → k ≤ 632 → ∃ (p : ℕ) (_ : p.Prime) (b : Fin (k + 1) → ℕ) (_ : StrictMono b), AllModProdEqualsOne p b

def H2 : Prop :=
  ∀ k : ℕ, 632 < k → ∃ (p : ℕ) (_ : p.Prime) (b : Fin (k + 1) → ℕ) (_ : StrictMono b), AllModProdEqualsOne p b

theorem main : H1 → H2 → OMA.R_Erdos1056_erdos_1056_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 632
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos1056_erdos_1056_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
