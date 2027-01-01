import OMAReductions.R_mse_2161989_R3_H2_R1

/-!
Refine H2 at s = 692.
-/

namespace OMA.R_mse_2161989_R3_H2_R1_H2_R1

open OMA.S_mse_2161989 (f)

def H1 : Prop :=
  ∀ s : ℕ, 346 < s → s ≤ 692 → ¬ s.Prime → ¬ IsSquare s →
    (¬ ∃ b : ℕ, 0 < b ∧ b ≤ 6 ∧ IsSquare (s * b ^ 2 + 1)) →
    ∃ p : ℕ, p.Prime ∧ p < s ∧ f s < f p

def H2 : Prop :=
  ∀ s : ℕ, 692 < s → ¬ s.Prime → ¬ IsSquare s →
    (¬ ∃ b : ℕ, 0 < b ∧ b ≤ 6 ∧ IsSquare (s * b ^ 2 + 1)) →
    ∃ p : ℕ, p.Prime ∧ p < s ∧ f s < f p

theorem main : H1 → H2 → OMA.R_mse_2161989_R3_H2_R1.H2 := by
  intro h1 h2 s hlo
  by_cases h : s ≤ 692
  · exact h1 s hlo h
  · exact h2 s (Nat.lt_of_not_ge h)

end OMA.R_mse_2161989_R3_H2_R1_H2_R1
