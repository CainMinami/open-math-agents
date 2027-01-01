import OMAReductions.R_Erdos402_erdos_402_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at x = 3402298.
-/

namespace OMA.R_Erdos402_erdos_402_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ x : ℕ, 1701149 < x → x ≤ 3402298 → x ≤ 4440000000000 → ∃ r : ℕ, r.Prime ∧ r ≤ x ∧ x ≤ r + 651

def H2 : Prop :=
  ∀ x : ℕ, 3402298 < x → x ≤ 4440000000000 → ∃ r : ℕ, r.Prime ∧ r ≤ x ∧ x ≤ r + 651

theorem main : H1 → H2 → OMA.R_Erdos402_erdos_402_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 x hlo
  by_cases h : x ≤ 3402298
  · exact h1 x hlo h
  · exact h2 x (Nat.lt_of_not_ge h)

end OMA.R_Erdos402_erdos_402_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
