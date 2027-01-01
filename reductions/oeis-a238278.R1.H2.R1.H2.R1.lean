import OMAReductions.R_oeis_a238278_R1_H2_R1

/-!
Refine H2 at n = 606.
-/

namespace OMA.R_oeis_a238278_R1_H2_R1_H2_R1

open OMA.S_oeis_a238278

def H1 : Prop :=
  ∀ n : ℕ, 303 < n → n ≤ 606 → ∃ p, p.Prime ∧ p < n ∧
          (Nat.primeCounting (p * n - 1) - Nat.primeCounting ((p - 1) * n)).Prime

def H2 : Prop :=
  ∀ n : ℕ, 606 < n → ∃ p, p.Prime ∧ p < n ∧
          (Nat.primeCounting (p * n - 1) - Nat.primeCounting ((p - 1) * n)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a238278_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 606
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a238278_R1_H2_R1_H2_R1
