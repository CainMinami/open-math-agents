import OMAReductions.R_OeisA110854_conjecture_R1_H2_R1

/-!
Refine H2 at d = 664.
-/

namespace OMA.R_OeisA110854_conjecture_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ d : ℕ, 332 < d → d ≤ 664 → (d = 1 ∨ Even d) →
    ∃ n : ℕ, 0 < n ∧ d = (OeisA110854.a n).natAbs

def H2 : Prop :=
  ∀ d : ℕ, 664 < d → (d = 1 ∨ Even d) →
    ∃ n : ℕ, 0 < n ∧ d = (OeisA110854.a n).natAbs

theorem main : H1 → H2 → OMA.R_OeisA110854_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 d hlo
  by_cases h : d ≤ 664
  · exact h1 d hlo h
  · exact h2 d (Nat.lt_of_not_ge h)

end OMA.R_OeisA110854_conjecture_R1_H2_R1_H2_R1
