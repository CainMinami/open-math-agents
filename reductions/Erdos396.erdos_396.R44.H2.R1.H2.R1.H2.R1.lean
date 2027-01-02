import OMAReductions.R_Erdos396_erdos_396_R44_H2_R1_H2_R1

/-!
Refine H2 at k = 600.
-/

namespace OMA.R_Erdos396_erdos_396_R44_H2_R1_H2_R1_H2_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ, 300 < k → k ≤ 600 → ∃ C : ℕ, ∀ M : ℕ, ∃ X : ℕ, M ≤ X ∧
    X ≤ C * ((Ioc k X).filter fun n => ∀ p : ℕ, p.Prime → k+1 < p →
      n.factorization p + (k.factorial.factorization p + ((n-1).choose k).factorization p) ≤ ((Ico 1 (Nat.log p (2*n) + 1)).filter fun i => p^i ≤ n % p^i + n % p^i).card).card

def H2 : Prop :=
  ∀ k : ℕ, 600 < k → ∃ C : ℕ, ∀ M : ℕ, ∃ X : ℕ, M ≤ X ∧
    X ≤ C * ((Ioc k X).filter fun n => ∀ p : ℕ, p.Prime → k+1 < p →
      n.factorization p + (k.factorial.factorization p + ((n-1).choose k).factorization p) ≤ ((Ico 1 (Nat.log p (2*n) + 1)).filter fun i => p^i ≤ n % p^i + n % p^i).card).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R44_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 600
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos396_erdos_396_R44_H2_R1_H2_R1_H2_R1
