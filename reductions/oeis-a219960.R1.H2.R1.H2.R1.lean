import OMAReductions.R_oeis_a219960_R1_H2_R1

/-!
Refine H2 at m = 20.
-/

namespace OMA.R_oeis_a219960_R1_H2_R1_H2_R1

open OMA.S_oeis_a219960

def H1 : Prop :=
  ∀ m r : ℕ, 10 < m → m ≤ 20 → 3 * m < 2 * r → r ≤ 2 * m - 2 →
    ∃ B : ℕ, ∀ k : ℕ, g^[k] (m ^ 2 - r) ≤ B

def H2 : Prop :=
  ∀ m r : ℕ, 20 < m → 3 * m < 2 * r → r ≤ 2 * m - 2 →
    ∃ B : ℕ, ∀ k : ℕ, g^[k] (m ^ 2 - r) ≤ B

theorem main : H1 → H2 → OMA.R_oeis_a219960_R1_H2_R1.H2 := by
  intro h1 h2 m r hlo
  by_cases h : m ≤ 20
  · exact h1 m r hlo h
  · exact h2 m r (Nat.lt_of_not_ge h)

end OMA.R_oeis_a219960_R1_H2_R1_H2_R1
