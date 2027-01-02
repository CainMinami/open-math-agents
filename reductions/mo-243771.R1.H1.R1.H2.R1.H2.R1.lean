import OMAReductions.R_mo_243771_R1_H1_R1_H2_R1

/-!
Refine H2 at p = 600.
-/

namespace OMA.R_mo_243771_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, 300 < p → p ≤ 600 → p.Prime → 5 < p → p % 4 = 1 →
    ¬ ((p % 3 = 2 ∧ ((p + 1) / 6).Prime) ∨ (p % 3 = 1 ∧ ((5 * p + 1) / 6).Prime)) →
    ∃ q k : ℕ, q.Prime ∧ q < p ∧ 2 ≤ k ∧ k ≤ (p - 1) / 2 ∧
      ((2 < k ∧ q ≡ k.factorial [MOD p]) ∨
        (q : ZMod p) * (k.factorial : ZMod p) = (-1) ^ (k + 1))

def H2 : Prop :=
  ∀ p : ℕ, 600 < p → p.Prime → 5 < p → p % 4 = 1 →
    ¬ ((p % 3 = 2 ∧ ((p + 1) / 6).Prime) ∨ (p % 3 = 1 ∧ ((5 * p + 1) / 6).Prime)) →
    ∃ q k : ℕ, q.Prime ∧ q < p ∧ 2 ≤ k ∧ k ≤ (p - 1) / 2 ∧
      ((2 < k ∧ q ≡ k.factorial [MOD p]) ∨
        (q : ZMod p) * (k.factorial : ZMod p) = (-1) ^ (k + 1))

theorem main : H1 → H2 → OMA.R_mo_243771_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 600
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_mo_243771_R1_H1_R1_H2_R1_H2_R1
