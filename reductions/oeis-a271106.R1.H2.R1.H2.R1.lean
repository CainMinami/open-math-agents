import OMAReductions.R_oeis_a271106_R1_H2_R1

/-!
Refine H2 at n = 604.
-/

namespace OMA.R_oeis_a271106_R1_H2_R1_H2_R1

open OMA.S_oeis_a271106

def H1 : Prop :=
  ∀ n : ℕ, 302 < n → n ≤ 604 → (a n = 1 →
     n ∈ ({2, 3, 4, 6, 9, 13, 16, 20, 21, 24, 25, 44, 50, 51, 65, 84, 189, 290, 484, 616, 664,
     680, 917, 1501, 1639, 3013} : Finset ℕ))

def H2 : Prop :=
  ∀ n : ℕ, 604 < n → (a n = 1 →
     n ∈ ({2, 3, 4, 6, 9, 13, 16, 20, 21, 24, 25, 44, 50, 51, 65, 84, 189, 290, 484, 616, 664,
     680, 917, 1501, 1639, 3013} : Finset ℕ))

theorem main : H1 → H2 → OMA.R_oeis_a271106_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 604
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a271106_R1_H2_R1_H2_R1
