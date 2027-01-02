import OMAReductions.R_mo_504015_R2_H2_R1_H2_R1

/-!
Refine H2 at q = 600.
-/

namespace OMA.R_mo_504015_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ q : ℕ, 300 < q → q ≤ 600 → q.Prime → q % 4 = 3 → ¬ (2 * q + 1).Prime →
    ∃ p : ℕ, p.Prime ∧ q < p ∧ orderOf (q : ZMod p) = p - 1

def H2 : Prop :=
  ∀ q : ℕ, 600 < q → q.Prime → q % 4 = 3 → ¬ (2 * q + 1).Prime →
    ∃ p : ℕ, p.Prime ∧ q < p ∧ orderOf (q : ZMod p) = p - 1

theorem main : H1 → H2 → OMA.R_mo_504015_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 q hlo
  by_cases h : q ≤ 600
  · exact h1 q hlo h
  · exact h2 q (Nat.lt_of_not_ge h)

end OMA.R_mo_504015_R2_H2_R1_H2_R1_H2_R1
