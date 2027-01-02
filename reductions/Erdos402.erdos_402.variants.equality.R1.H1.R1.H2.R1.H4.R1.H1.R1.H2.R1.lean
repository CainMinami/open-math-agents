import OMAReductions.R_Erdos402_erdos_402_variants_equality_R1_H1_R1_H2_R1_H4_R1_H1_R1

/-!
Refine H2 at x = 29187633042.
-/

namespace OMA.R_Erdos402_erdos_402_variants_equality_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ x : ℕ, 14593816521 < x → x ≤ 29187633042 → x ≤ 18460728000 →
    ∃ r : ℕ, r.Prime ∧ r ≤ x ∧ 28314000*(x-r) ≤ x

def H2 : Prop :=
  ∀ x : ℕ, 29187633042 < x → x ≤ 18460728000 →
    ∃ r : ℕ, r.Prime ∧ r ≤ x ∧ 28314000*(x-r) ≤ x

theorem main : H1 → H2 → OMA.R_Erdos402_erdos_402_variants_equality_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro h1 h2 x hlo
  by_cases h : x ≤ 29187633042
  · exact h1 x hlo h
  · exact h2 x (Nat.lt_of_not_ge h)

end OMA.R_Erdos402_erdos_402_variants_equality_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
