import OMAReductions.R_oeis_a275300_R1_H2_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_oeis_a275300_R1_H2_R1_H2_R1

open OMA.S_oeis_a275300

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 600 → (a n = 1 →
     n ∈ ({0, 5, 12, 20, 23, 31, 47, 71, 103, 148, 164} : Finset ℕ))

def H2 : Prop :=
  ∀ n : ℕ, 600 < n → (a n = 1 →
     n ∈ ({0, 5, 12, 20, 23, 31, 47, 71, 103, 148, 164} : Finset ℕ))

theorem main : H1 → H2 → OMA.R_oeis_a275300_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 600
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a275300_R1_H2_R1_H2_R1
