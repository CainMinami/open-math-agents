import OMAReductions.R_OeisA135508_conjecture_R2_H1_R2_H2_R1_H2_R1

/-!
Refine H2 at q = 2002300.
-/

namespace OMA.R_OeisA135508_conjecture_R2_H1_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ q : ℕ, 1001150 < q → q ≤ 2002300 → q.Prime → ∃ r : ℕ, r.Prime ∧ r ≤ q^3 ∧ q ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2)

def H2 : Prop :=
  ∀ q : ℕ, 2002300 < q → q.Prime → ∃ r : ℕ, r.Prime ∧ r ≤ q^3 ∧ q ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2)

theorem main : H1 → H2 → OMA.R_OeisA135508_conjecture_R2_H1_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 q hlo
  by_cases h : q ≤ 2002300
  · exact h1 q hlo h
  · exact h2 q (Nat.lt_of_not_ge h)

end OMA.R_OeisA135508_conjecture_R2_H1_R2_H2_R1_H2_R1_H2_R1
