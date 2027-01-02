import OMAStatements.S_oeis_a280520_c2

-- Reduction oeis-a280520-c2.R1 of A280520: Triangle read by rows: T(n,k) = number of increasing sequences of n positive integers with reciprocals adding up to k (k=1,2,...,A
-- Credit: @adavidzh

namespace OMA.R_oeis_a280520_c2_R1
open OMA.S_oeis_a280520_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 3 < n → ⌊harmonic (n + 1)⌋ = ⌊harmonic n⌋ + 1 →
      ∀ S : Finset ℕ, 0 ∉ S → S.card = n →
        ∑ x ∈ S, (1 : ℚ) / (x : ℚ) = (⌊harmonic n⌋ : ℚ) → 1 ∈ S

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 3 < n → ⌊harmonic (n + 1)⌋ = ⌊harmonic n⌋ + 1 →
      ∀ S : Finset ℕ, 0 ∉ S → S.card = n →
        ∑ x ∈ S, (1 : ℚ) / (x : ℚ) = (⌊harmonic n⌋ : ℚ) → 1 ∈ S

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a280520_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a280520_c2_R1
