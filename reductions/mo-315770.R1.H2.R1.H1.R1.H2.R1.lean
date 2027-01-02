import OMAReductions.R_mo_315770_R1_H2_R1_H1_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_mo_315770_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 600 → (∀ p k : ℕ, p.Prime → n ≠ p ^ k) →
    (∀ p : ℕ, p.Prime → (p ^ (n + 1).factorization p) ^ 2 ≤ n + 1) → ¬ Squarefree n →
    (¬ ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≠ r ∧ n = p ^ 2 * r) →
    ∃ d₀ ∈ n.divisors, ∃ p a : ℕ, p.Prime ∧ p ^ a ∣ d₀ + 1 ∧
      ∀ d ∈ n.divisors, d ≠ d₀ → ¬ p ^ a ∣ d + 1

def H2 : Prop :=
  ∀ n : ℕ, 600 < n → (∀ p k : ℕ, p.Prime → n ≠ p ^ k) →
    (∀ p : ℕ, p.Prime → (p ^ (n + 1).factorization p) ^ 2 ≤ n + 1) → ¬ Squarefree n →
    (¬ ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≠ r ∧ n = p ^ 2 * r) →
    ∃ d₀ ∈ n.divisors, ∃ p a : ℕ, p.Prime ∧ p ^ a ∣ d₀ + 1 ∧
      ∀ d ∈ n.divisors, d ≠ d₀ → ¬ p ^ a ∣ d + 1

theorem main : H1 → H2 → OMA.R_mo_315770_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 600
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_mo_315770_R1_H2_R1_H1_R1_H2_R1
