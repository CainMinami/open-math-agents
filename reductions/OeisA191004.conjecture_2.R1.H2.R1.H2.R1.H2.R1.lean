import OMAReductions.R_OeisA191004_conjecture_2_R1_H2_R1_H2_R1

/-!
Refine H2 at m = 10300.
-/

namespace OMA.R_OeisA191004_conjecture_2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 5150 < m → m ≤ 10300 → Odd m → m ∉ ({105, 247, 255, 1105} : Finset ℕ) → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 2 * q ∧ ∀ p' ∈ (m).primeFactors, jacobiSym (q : ℤ) p' = 1

def H2 : Prop :=
  ∀ m : ℕ, 10300 < m → Odd m → m ∉ ({105, 247, 255, 1105} : Finset ℕ) → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 2 * q ∧ ∀ p' ∈ (m).primeFactors, jacobiSym (q : ℤ) p' = 1

theorem main : H1 → H2 → OMA.R_OeisA191004_conjecture_2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 10300
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_OeisA191004_conjecture_2_R1_H2_R1_H2_R1_H2_R1
