import OMAReductions.R_oeis_a400802_R1_H2_R1_H1_R1

/-!
Refine H2 at n = 622.
-/

namespace OMA.R_oeis_a400802_R1_H2_R1_H1_R1_H2_R1

open OMA.S_oeis_a400802

def H1 : Prop :=
  ∀ n : ℕ, 311 < n → n ≤ 622 → Odd n → 5 ∣ n → a n = 2 * Nat.totient n + 3 + 2

def H2 : Prop :=
  ∀ n : ℕ, 622 < n → Odd n → 5 ∣ n → a n = 2 * Nat.totient n + 3 + 2

theorem main : H1 → H2 → OMA.R_oeis_a400802_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 622
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a400802_R1_H2_R1_H1_R1_H2_R1
