import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1_H2_R3_H2_R1

/-!
Refine H2 at k = 634.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1_H2_R3_H2_R1_H2_R1

open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ, 317 < k → k ≤ 634 → (∃ n : ℕ, n.descFactorial (k + 1) ∣ n.centralBinom) →
    ∃ Q r d : ℕ, 0 < Q ∧ 0 < d ∧ ∀ M : ℕ, ∃ T ≥ M, T ≤ d *
      ((Finset.range T).filter fun t => ∀ i ∈ Finset.range (k + 2),
        ∀ p : ℕ, p.Prime → p ∣ Q * t + r + i + 1 →
          (Q * t + r + i + 1).factorization p ≤
            ((Finset.range (Nat.log p (Q * t + r + i + 1) + 1)).filter
              (fun s => p ≤ 2 * (((Q * t + r + i + 1) / p ^ s) % p))).card).card

def H2 : Prop :=
  ∀ k : ℕ, 634 < k → (∃ n : ℕ, n.descFactorial (k + 1) ∣ n.centralBinom) →
    ∃ Q r d : ℕ, 0 < Q ∧ 0 < d ∧ ∀ M : ℕ, ∃ T ≥ M, T ≤ d *
      ((Finset.range T).filter fun t => ∀ i ∈ Finset.range (k + 2),
        ∀ p : ℕ, p.Prime → p ∣ Q * t + r + i + 1 →
          (Q * t + r + i + 1).factorization p ≤
            ((Finset.range (Nat.log p (Q * t + r + i + 1) + 1)).filter
              (fun s => p ≤ 2 * (((Q * t + r + i + 1) / p ^ s) % p))).card).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1_H2_R3_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 634
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1_H2_R3_H2_R1_H2_R1
