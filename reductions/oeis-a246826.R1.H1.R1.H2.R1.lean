import OMAReductions.R_oeis_a246826_R1_H1_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_oeis_a246826_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 600 → (∀ p : ℕ, n ^ 2 + n < p → p < n ^ 2 + 3 * n + 2 →
      ¬ _root_.OMA.S_oeis_a246826.IsTwinPrimeMember p) → (n = 0 ∨ n = 10 ∨ n = 26 ∨ n = 30 ∨ n = 36 ∨ n = 136 ∨ n = 156 ∨ n = 433)

def H2 : Prop :=
  ∀ n : ℕ, 600 < n → (∀ p : ℕ, n ^ 2 + n < p → p < n ^ 2 + 3 * n + 2 →
      ¬ _root_.OMA.S_oeis_a246826.IsTwinPrimeMember p) → (n = 0 ∨ n = 10 ∨ n = 26 ∨ n = 30 ∨ n = 36 ∨ n = 136 ∨ n = 156 ∨ n = 433)

theorem main : H1 → H2 → OMA.R_oeis_a246826_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 600
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a246826_R1_H1_R1_H2_R1
