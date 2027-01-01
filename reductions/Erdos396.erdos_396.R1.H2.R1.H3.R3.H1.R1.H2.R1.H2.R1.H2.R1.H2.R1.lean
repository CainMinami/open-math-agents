import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at k = 634.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ, 317 < k → k ≤ 634 → (∃ n : ℕ, n.descFactorial (k + 1) ∣ n.centralBinom) →
    ∃ d : ℕ, 0 < d ∧ ∀ M : ℕ, ∃ N ≥ M, N ≤ d *
      ((Finset.range N).filter fun a => ∀ i ∈ Finset.range (k + 2),
        ∀ p : ℕ, p.Prime → p ∣ a + i + 1 →
          (a + i + 1).factorization p ≤
            ∑ j ∈ Finset.Ico 1 (2 * (a + i + 1) + 1), ((2 * (a + i + 1)) / p ^ j - 2 * ((a + i + 1) / p ^ j))).card

def H2 : Prop :=
  ∀ k : ℕ, 634 < k → (∃ n : ℕ, n.descFactorial (k + 1) ∣ n.centralBinom) →
    ∃ d : ℕ, 0 < d ∧ ∀ M : ℕ, ∃ N ≥ M, N ≤ d *
      ((Finset.range N).filter fun a => ∀ i ∈ Finset.range (k + 2),
        ∀ p : ℕ, p.Prime → p ∣ a + i + 1 →
          (a + i + 1).factorization p ≤
            ∑ j ∈ Finset.Ico 1 (2 * (a + i + 1) + 1), ((2 * (a + i + 1)) / p ^ j - 2 * ((a + i + 1) / p ^ j))).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 634
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
