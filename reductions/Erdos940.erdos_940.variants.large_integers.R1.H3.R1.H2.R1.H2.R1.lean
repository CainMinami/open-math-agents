import OMAReductions.R_Erdos940_erdos_940_variants_large_integers_R1_H3_R1_H2_R1

/-!
Refine H2 at r = 30.
-/

namespace OMA.R_Erdos940_erdos_940_variants_large_integers_R1_H3_R1_H2_R1_H2_R1

open Filter

def H1 : Prop :=
  ∀ r : ℕ, 15 < r → r ≤ 30 → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∀ v : Fin r → ℕ, (∀ i, r.Full (v i)) → ∑ i, v i ≠ n

def H2 : Prop :=
  ∀ r : ℕ, 30 < r → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∀ v : Fin r → ℕ, (∀ i, r.Full (v i)) → ∑ i, v i ≠ n

theorem main : H1 → H2 → OMA.R_Erdos940_erdos_940_variants_large_integers_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 r hlo
  by_cases h : r ≤ 30
  · exact h1 r hlo h
  · exact h2 r (Nat.lt_of_not_ge h)

end OMA.R_Erdos940_erdos_940_variants_large_integers_R1_H3_R1_H2_R1_H2_R1
