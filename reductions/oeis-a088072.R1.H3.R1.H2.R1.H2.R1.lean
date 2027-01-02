import OMAReductions.R_oeis_a088072_R1_H3_R1_H2_R1

/-!
Refine H2 at e = 200.
-/

namespace OMA.R_oeis_a088072_R1_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ e : ℕ, 100 < e → e ≤ 200 → ∃ B : ℕ, ∀ a b : ℕ, 1 < a → a^e+2=b^2 → b ≤ B

def H2 : Prop :=
  ∀ e : ℕ, 200 < e → ∃ B : ℕ, ∀ a b : ℕ, 1 < a → a^e+2=b^2 → b ≤ B

theorem main : H1 → H2 → OMA.R_oeis_a088072_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 e hlo
  by_cases h : e ≤ 200
  · exact h1 e hlo h
  · exact h2 e (Nat.lt_of_not_ge h)

end OMA.R_oeis_a088072_R1_H3_R1_H2_R1_H2_R1
