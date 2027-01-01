import OMAStatements.S_oeis_a002049

-- Reduction oeis-a002049.R1 of A002049: Prime numbers of measurement.
-- Credit: @adavidzh

namespace OMA.R_oeis_a002049_R1
open OMA.S_oeis_a002049
open Filter

/-- First half. -/
def H1 : Prop :=
  ∀ (s : ℕ → ℕ), Function.Injective s → IsSegmented s →
      Tendsto (fun n : ℕ => ((∑ k ∈ Finset.range n, s k : ℕ) : ℝ) /
        ((1 / 2) * (n : ℝ) ^ 2 * Real.log n / Real.log (Real.log n))) atTop (nhds 1)

/-- Second half. -/
def H2 : Prop :=
  ∀ (s : ℕ → ℕ), ¬ Function.Injective s → IsSegmented s →
      Tendsto (fun n : ℕ => ((∑ k ∈ Finset.range n, s k : ℕ) : ℝ) /
        ((1 / 2) * (n : ℝ) ^ 2 * Real.log n / Real.log (Real.log n))) atTop (nhds 1)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a002049.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro s
  by_cases hc : Function.Injective s
  · exact @h1 s hc
  · exact @h2 s hc

end OMA.R_oeis_a002049_R1
