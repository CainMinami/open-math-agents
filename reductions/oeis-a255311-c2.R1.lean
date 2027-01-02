import OMAStatements.S_oeis_a255311_c2

-- Reduction oeis-a255311-c2.R1 of A255311: Decimal expansion of the prime gap constant (concatenate the sizes of prime gaps, A001223).
-- Credit: @adavidzh

namespace OMA.R_oeis_a255311_c2_R1
open OMA.S_oeis_a255311_c2
open Filter
open scoped Classical

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → 0 < k → ∀ w : Fin k → Fin 10,
      Tendsto (fun N : ℕ => (occurrences w N : ℝ) / (N : ℝ))
        atTop (nhds ((1 : ℝ) / 10 ^ k))

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → 0 < k → ∀ w : Fin k → Fin 10,
      Tendsto (fun N : ℕ => (occurrences w N : ℝ) / (N : ℝ))
        atTop (nhds ((1 : ℝ) / 10 ^ k))

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a255311_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_oeis_a255311_c2_R1
