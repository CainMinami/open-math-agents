import OMAReductions.R_ABC_abc_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at m = 20.
-/

namespace OMA.R_ABC_abc_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 10 < m → m ≤ 20 → m ≠ 1 → ∃ B : ℕ, ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → B < ABC.radical (a * b * (a + b)) → (2 * (a ^ 2 + a * b + b ^ 2)) ^ m ≤ (ABC.radical (a * b * (a + b))) ^ (2 * m + 2)

def H2 : Prop :=
  ∀ m : ℕ, 20 < m → m ≠ 1 → ∃ B : ℕ, ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → B < ABC.radical (a * b * (a + b)) → (2 * (a ^ 2 + a * b + b ^ 2)) ^ m ≤ (ABC.radical (a * b * (a + b))) ^ (2 * m + 2)

theorem main : H1 → H2 → OMA.R_ABC_abc_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 20
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_ABC_abc_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
