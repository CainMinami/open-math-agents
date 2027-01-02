import OMAReductions.R_mo_301039_R2_H2_R1

/-!
Refine H2 at p = 600.
-/

namespace OMA.R_mo_301039_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, 300 < p → p ≤ 600 → p.Prime → p ≠ 2 →
    ¬ (p % 12 = 5 ∧ ∃ a : ℕ, p - 1 = 2 ^ a) →
    ∃ k m : ℕ, Nat.centralBinom k + Nat.centralBinom m < p ∧
      orderOf ((Nat.centralBinom k + Nat.centralBinom m : ℕ) : ZMod p) = p - 1

def H2 : Prop :=
  ∀ p : ℕ, 600 < p → p.Prime → p ≠ 2 →
    ¬ (p % 12 = 5 ∧ ∃ a : ℕ, p - 1 = 2 ^ a) →
    ∃ k m : ℕ, Nat.centralBinom k + Nat.centralBinom m < p ∧
      orderOf ((Nat.centralBinom k + Nat.centralBinom m : ℕ) : ZMod p) = p - 1

theorem main : H1 → H2 → OMA.R_mo_301039_R2_H2_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 600
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_mo_301039_R2_H2_R1_H2_R1
