import OMAReductions.R_oeis_a339247_R1_H1_R1

/-!
Refine H2 at q = 600.
-/

namespace OMA.R_oeis_a339247_R1_H1_R1_H2_R1

open OMA.S_oeis_a339247

def H1 : Prop :=
  ∀ q : ℕ, 300 < q → q ≤ 600 → q.Prime → q % 3 = 1 → 13 ≤ q → ∃ p : ℕ, p.Prime ∧ inv p = 2 * q

def H2 : Prop :=
  ∀ q : ℕ, 600 < q → q.Prime → q % 3 = 1 → 13 ≤ q → ∃ p : ℕ, p.Prime ∧ inv p = 2 * q

theorem main : H1 → H2 → OMA.R_oeis_a339247_R1_H1_R1.H2 := by
  intro h1 h2 q hlo
  by_cases h : q ≤ 600
  · exact h1 q hlo h
  · exact h2 q (Nat.lt_of_not_ge h)

end OMA.R_oeis_a339247_R1_H1_R1_H2_R1
