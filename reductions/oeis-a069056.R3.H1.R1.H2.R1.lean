import OMAReductions.R_oeis_a069056_R3_H1_R1

/-!
Refine H2 at c = 604.
-/

namespace OMA.R_oeis_a069056_R3_H1_R1_H2_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ c : ℕ, 302 < c → c ≤ 604 → Even c → ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → 2 ∈ P → 3 ≤ P.card →
    ¬ ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ∣ p ^ c - 1 → r ∈ P

def H2 : Prop :=
  ∀ c : ℕ, 604 < c → Even c → ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → 2 ∈ P → 3 ≤ P.card →
    ¬ ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ∣ p ^ c - 1 → r ∈ P

theorem main : H1 → H2 → OMA.R_oeis_a069056_R3_H1_R1.H2 := by
  intro h1 h2 c hlo
  by_cases h : c ≤ 604
  · exact h1 c hlo h
  · exact h2 c (Nat.lt_of_not_ge h)

end OMA.R_oeis_a069056_R3_H1_R1_H2_R1
