import OMAReductions.R_oeis_a306238_R1_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at n = 160.
-/

namespace OMA.R_oeis_a306238_R1_H2_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 80 < n → n ≤ 160 → Odd n → ¬ (n+2).Prime →
    (¬ ∃ k r : ℕ, (n+k+1).Prime ∧ n+k+1 ≤ 3*n ∧ r < n+k+1 ∧ Odd r ∧
      ((Even k ∧ k.factorial*r+1=n+k+1) ∨ (Odd k ∧ k.factorial*r=n+k+2))) →
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3*n ∧ Odd (n.factorial / j)

def H2 : Prop :=
  ∀ n : ℕ, 160 < n → Odd n → ¬ (n+2).Prime →
    (¬ ∃ k r : ℕ, (n+k+1).Prime ∧ n+k+1 ≤ 3*n ∧ r < n+k+1 ∧ Odd r ∧
      ((Even k ∧ k.factorial*r+1=n+k+1) ∨ (Odd k ∧ k.factorial*r=n+k+2))) →
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3*n ∧ Odd (n.factorial / j)

theorem main : H1 → H2 → OMA.R_oeis_a306238_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 160
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a306238_R1_H2_R1_H1_R1_H2_R1_H2_R1
