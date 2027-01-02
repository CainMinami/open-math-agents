import OMAReductions.R_oeis_a386888_R1_H1_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_oeis_a386888_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 600 → Odd n → 905 < n →
    ∃ u v : ℕ, OMA.S_oeis_a386888.isSumThreeConsecutivePrimes u ∧
      OMA.S_oeis_a386888.isSumThreeConsecutivePrimes v ∧ v ≤ n / 2 ∧ u + 2 * v = n

def H2 : Prop :=
  ∀ n : ℕ, 600 < n → Odd n → 905 < n →
    ∃ u v : ℕ, OMA.S_oeis_a386888.isSumThreeConsecutivePrimes u ∧
      OMA.S_oeis_a386888.isSumThreeConsecutivePrimes v ∧ v ≤ n / 2 ∧ u + 2 * v = n

theorem main : H1 → H2 → OMA.R_oeis_a386888_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 600
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a386888_R1_H1_R1_H2_R1
