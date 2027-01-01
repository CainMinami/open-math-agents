import OMAReductions.R_oeis_a240697_R1_H2_R1

/-!
Refine H2 at n = 602.
-/

namespace OMA.R_oeis_a240697_R1_H2_R1_H2_R1

open OMA.S_oeis_a240697

def H1 : Prop :=
  ∀ n : ℕ, 301 < n → n ≤ 602 → n ∉ listed → n ∉ ({5, 7, 8, 9, 10, 716} : Finset ℕ) →
    n % 3 ≠ 0 →
    ∃ p q : ℕ, p % 3 = n % 3 ∧ q % 3 = n % 3 ∧ p.Prime ∧ (p + 6).Prime ∧
      q.Prime ∧ (q + 6).Prime ∧ p + 6 ≤ q ∧ p + q + 6 = 2 * n

def H2 : Prop :=
  ∀ n : ℕ, 602 < n → n ∉ listed → n ∉ ({5, 7, 8, 9, 10, 716} : Finset ℕ) →
    n % 3 ≠ 0 →
    ∃ p q : ℕ, p % 3 = n % 3 ∧ q % 3 = n % 3 ∧ p.Prime ∧ (p + 6).Prime ∧
      q.Prime ∧ (q + 6).Prime ∧ p + 6 ≤ q ∧ p + q + 6 = 2 * n

theorem main : H1 → H2 → OMA.R_oeis_a240697_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 602
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a240697_R1_H2_R1_H2_R1
