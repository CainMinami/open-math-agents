import OMAReductions.R_oeis_a087596_R1_H2_R1

/-!
Refine H2 at n = 200.
-/

namespace OMA.R_oeis_a087596_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 100 < n → n ≤ 200 → ∃ p : ℕ, p.Prime ∧ 10 ^ (n - 1) ≤ p ∧ p < 10 ^ n ∧
      (OMA.S_oeis_a087596.dd p).Prime

def H2 : Prop :=
  ∀ n : ℕ, 200 < n → ∃ p : ℕ, p.Prime ∧ 10 ^ (n - 1) ≤ p ∧ p < 10 ^ n ∧
      (OMA.S_oeis_a087596.dd p).Prime

theorem main : H1 → H2 → OMA.R_oeis_a087596_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 200
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a087596_R1_H2_R1_H2_R1
