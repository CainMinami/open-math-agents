import OMAReductions.R_oeis_a076445_R1_H3_R1_H1_R1

/-!
Refine H2 at t = 600.
-/

namespace OMA.R_oeis_a076445_R1_H3_R1_H1_R1_H2_R1

open OMA.S_oeis_a076445 (Powerful)

def H1 : Prop :=
  ∀ t : ℕ, 300 < t → t ≤ 600 → Powerful (6 * t + 5) → Powerful (6 * t + 7) →
    ¬ Powerful (36 * (t + 1) ^ 2 + 1)

def H2 : Prop :=
  ∀ t : ℕ, 600 < t → Powerful (6 * t + 5) → Powerful (6 * t + 7) →
    ¬ Powerful (36 * (t + 1) ^ 2 + 1)

theorem main : H1 → H2 → OMA.R_oeis_a076445_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 t hlo
  by_cases h : t ≤ 600
  · exact h1 t hlo h
  · exact h2 t (Nat.lt_of_not_ge h)

end OMA.R_oeis_a076445_R1_H3_R1_H1_R1_H2_R1
