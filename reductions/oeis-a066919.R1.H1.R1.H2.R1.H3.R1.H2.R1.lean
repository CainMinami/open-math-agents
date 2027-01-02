import OMAReductions.R_oeis_a066919_R1_H1_R1_H2_R1_H3_R1

/-!
Refine H2 at r = 600.
-/

namespace OMA.R_oeis_a066919_R1_H1_R1_H2_R1_H3_R1_H2_R1

open OMA.S_oeis_a066919 (sigma)

def H1 : Prop :=
  ∀ r : ℕ, 300 < r → r ≤ 600 → Odd r → 1 < r → ¬ Squarefree r → ¬ IsPrimePow r →
    (∀ k : ℕ, IsSquare (sigma^[k] (r^2))) →
    (∀ B k : ℕ, B.factorial ^ (2 * B.factorial + 1) ≤ k →
      ∃ q : ℕ, q.Prime ∧ B < q ∧ q ∣ sigma^[k] (r^2) * sigma^[k+1] (r^2)) →
    False

def H2 : Prop :=
  ∀ r : ℕ, 600 < r → Odd r → 1 < r → ¬ Squarefree r → ¬ IsPrimePow r →
    (∀ k : ℕ, IsSquare (sigma^[k] (r^2))) →
    (∀ B k : ℕ, B.factorial ^ (2 * B.factorial + 1) ≤ k →
      ∃ q : ℕ, q.Prime ∧ B < q ∧ q ∣ sigma^[k] (r^2) * sigma^[k+1] (r^2)) →
    False

theorem main : H1 → H2 → OMA.R_oeis_a066919_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 r hlo
  by_cases h : r ≤ 600
  · exact h1 r hlo h
  · exact h2 r (Nat.lt_of_not_ge h)

end OMA.R_oeis_a066919_R1_H1_R1_H2_R1_H3_R1_H2_R1
