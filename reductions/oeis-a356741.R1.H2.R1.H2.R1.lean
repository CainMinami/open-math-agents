import OMAReductions.R_oeis_a356741_R1_H2_R1

/-!
Refine H2 at q = 2600.
-/

namespace OMA.R_oeis_a356741_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ q : ℕ, 1300 < q → q ≤ 2600 → q.Prime → q ≠ 2 → ¬ (q + 2).Prime → ¬ (q + 6).Prime → ¬ (q + 30).Prime → ∃ p : ℕ, p.Prime ∧ (q + primorial p).Prime

def H2 : Prop :=
  ∀ q : ℕ, 2600 < q → q.Prime → q ≠ 2 → ¬ (q + 2).Prime → ¬ (q + 6).Prime → ¬ (q + 30).Prime → ∃ p : ℕ, p.Prime ∧ (q + primorial p).Prime

theorem main : H1 → H2 → OMA.R_oeis_a356741_R1_H2_R1.H2 := by
  intro h1 h2 q hlo
  by_cases h : q ≤ 2600
  · exact h1 q hlo h
  · exact h2 q (Nat.lt_of_not_ge h)

end OMA.R_oeis_a356741_R1_H2_R1_H2_R1
