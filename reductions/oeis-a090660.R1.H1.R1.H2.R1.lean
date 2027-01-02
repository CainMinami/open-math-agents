import OMAReductions.R_oeis_a090660_R1_H1_R1

/-!
Refine H2 at n = 608.
-/

namespace OMA.R_oeis_a090660_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 304 < n → n ≤ 608 → Even n → ¬ (n + 1).Prime →
    (n.factorial + 1).Prime → ¬ ((n + 1).factorial + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 608 < n → Even n → ¬ (n + 1).Prime →
    (n.factorial + 1).Prime → ¬ ((n + 1).factorial + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a090660_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 608
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a090660_R1_H1_R1_H2_R1
