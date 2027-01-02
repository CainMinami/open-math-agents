import OMAReductions.R_mo_152946_R2_H2_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_mo_152946_R2_H2_R1_H2_R1

open OMA.S_mo_152946 (f)
open scoped BigOperators

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 600 → (∀ p : ℕ, ∃ E : ℕ, ∀ k : ℕ, (f^[k] n).factorization p ≤ E) →
    ∃ S : Finset ℕ, ∀ k : ℕ, (f^[k] n).primeFactors ⊆ S

def H2 : Prop :=
  ∀ n : ℕ, 600 < n → (∀ p : ℕ, ∃ E : ℕ, ∀ k : ℕ, (f^[k] n).factorization p ≤ E) →
    ∃ S : Finset ℕ, ∀ k : ℕ, (f^[k] n).primeFactors ⊆ S

theorem main : H1 → H2 → OMA.R_mo_152946_R2_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 600
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_mo_152946_R2_H2_R1_H2_R1
