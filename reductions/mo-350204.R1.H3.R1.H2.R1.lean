import OMAReductions.R_mo_350204_R1_H3_R1

/-!
Refine H2 at k = 600.
-/

namespace OMA.R_mo_350204_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 300 < k → k ≤ 600 → Odd k → 9 ≤ k → ∀ q : ℚ, 0 < q →
    ∃ a b c d : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ q = (a ^ k + b ^ k) / (c ^ k + d ^ k)

def H2 : Prop :=
  ∀ k : ℕ, 600 < k → Odd k → 9 ≤ k → ∀ q : ℚ, 0 < q →
    ∃ a b c d : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ q = (a ^ k + b ^ k) / (c ^ k + d ^ k)

theorem main : H1 → H2 → OMA.R_mo_350204_R1_H3_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 600
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_mo_350204_R1_H3_R1_H2_R1
