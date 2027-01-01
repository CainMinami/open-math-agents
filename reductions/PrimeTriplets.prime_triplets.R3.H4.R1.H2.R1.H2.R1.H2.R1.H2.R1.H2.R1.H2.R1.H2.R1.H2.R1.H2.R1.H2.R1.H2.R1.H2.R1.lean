import OMAReductions.R_PrimeTriplets_prime_triplets_R3_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Reduction PrimeTriplets.prime_triplets.R3.H4.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step PrimeTriplets.prime_triplets.R3.H4.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_PrimeTriplets_prime_triplets_R3_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open OMA.R_PrimeTriplets_prime_triplets_R3

/-- First half. -/
def H1 : Prop :=
  ∀ (M : ℕ), M % 2 = 0 → M % 2 ≠ 0 → M % 2 ≠ 0 → M % 2 ≠ 0 → M % 2 ≠ 0 → M % 2 ≠ 0 → M % 2 ≠ 0 → M % 2 ≠ 0 → M % 2 ≠ 0 → M % 2 ≠ 0 → M % 2 ≠ 0 → M % 2 ≠ 0 → M % 2 ≠ 0 → ∃ X ≥ M,
    let I := (Finset.Ico X (X ^ 2)) ×ˢ ({2, 4} : Finset ℕ)
    let V (m : ℕ) := if Squarefree m then
        ∑ d ∈ m.divisors, (moebius (m / d) : ℝ) * max (Real.log m - 2 * Real.log d) 0
      else 0
    let T (a b c : ℕ → ℝ) := ∑ i ∈ I, a i.1 * b (i.1 + i.2) * c (i.1 + 6) / i.1
    T V V V ≤ 8 * Real.log X

/-- Second half. -/
def H2 : Prop :=
  ∀ (M : ℕ), M % 2 ≠ 0 → M % 2 ≠ 0 → M % 2 ≠ 0 → M % 2 ≠ 0 → M % 2 ≠ 0 → M % 2 ≠ 0 → M % 2 ≠ 0 → M % 2 ≠ 0 → M % 2 ≠ 0 → M % 2 ≠ 0 → M % 2 ≠ 0 → M % 2 ≠ 0 → M % 2 ≠ 0 → ∃ X ≥ M,
    let I := (Finset.Ico X (X ^ 2)) ×ˢ ({2, 4} : Finset ℕ)
    let V (m : ℕ) := if Squarefree m then
        ∑ d ∈ m.divisors, (moebius (m / d) : ℝ) * max (Real.log m - 2 * Real.log d) 0
      else 0
    let T (a b c : ℕ → ℝ) := ∑ i ∈ I, a i.1 * b (i.1 + i.2) * c (i.1 + 6) / i.1
    T V V V ≤ 8 * Real.log X

theorem main : H1 → H2 →
    OMA.R_PrimeTriplets_prime_triplets_R3_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro M
  by_cases hc : M % 2 = 0
  · exact @h1 M hc
  · exact @h2 M hc

end OMA.R_PrimeTriplets_prime_triplets_R3_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
