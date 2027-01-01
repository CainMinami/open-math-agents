import OMAReductions.R_OeisA238568_conjecture_4_R2_H2_R1

/-!
Refine H2 at n = 12000.
-/

namespace OMA.R_OeisA238568_conjecture_4_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 6000 < n → n ≤ 12000 → let total := Nat.primeCounting (n ^ 2)
    ∃ r : ℕ, r.Prime ∧ r < total ∧
      let p := Nat.nth Nat.Prime (total - r - 1)
      n ≤ p + 1 ∧ p + 1 < n ^ 2 ∧ n ∣ p + 1

def H2 : Prop :=
  ∀ n : ℕ, 12000 < n → let total := Nat.primeCounting (n ^ 2)
    ∃ r : ℕ, r.Prime ∧ r < total ∧
      let p := Nat.nth Nat.Prime (total - r - 1)
      n ≤ p + 1 ∧ p + 1 < n ^ 2 ∧ n ∣ p + 1

theorem main : H1 → H2 → OMA.R_OeisA238568_conjecture_4_R2_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 12000
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_OeisA238568_conjecture_4_R2_H2_R1_H2_R1
