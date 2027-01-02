import OMAReductions.R_oeis_a033093_R1_H1_R1_H2_R1

/-!
Refine H2 at r = 40.
-/

namespace OMA.R_oeis_a033093_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a033093 Filter

def H1 : Prop :=
  ∀ r : ℕ, 20 < r → r ≤ 40 → ∀ T : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ((Nat.digits 2 n).filter (· = 0)).length = r → T ≤ a n

def H2 : Prop :=
  ∀ r : ℕ, 40 < r → ∀ T : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ((Nat.digits 2 n).filter (· = 0)).length = r → T ≤ a n

theorem main : H1 → H2 → OMA.R_oeis_a033093_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 r hlo
  by_cases h : r ≤ 40
  · exact h1 r hlo h
  · exact h2 r (Nat.lt_of_not_ge h)

end OMA.R_oeis_a033093_R1_H1_R1_H2_R1_H2_R1
