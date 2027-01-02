import OMAReductions.R_oeis_a235363_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 202000.
-/

namespace OMA.R_oeis_a235363_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 101000 < n → n ≤ 202000 → ¬ (2 * n + 1).Prime → Squarefree (2 * n + 1) →
    (1 + ∑ k ∈ Finset.Icc 1 (2 * n), k ^ (2 * n)) % (2 * n + 1) ≠ 0

def H2 : Prop :=
  ∀ n : ℕ, 202000 < n → ¬ (2 * n + 1).Prime → Squarefree (2 * n + 1) →
    (1 + ∑ k ∈ Finset.Icc 1 (2 * n), k ^ (2 * n)) % (2 * n + 1) ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a235363_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 202000
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a235363_R1_H2_R1_H2_R1_H2_R1
