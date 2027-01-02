import OMAStatements.S_oeis_a364837

-- Reduction oeis-a364837.R1 of A364837: Initial digit of 2^(2^n) = A001146(n).
-- Credit: @adavidzh

namespace OMA.R_oeis_a364837_R1
open OMA.S_oeis_a364837

/-- First half. -/
def H1 : Prop :=
  ∀ (d : ℕ), d % 2 = 0 → 1 ≤ d → d ≤ 9 →
    Filter.Tendsto
      (fun N : ℕ => (((Finset.range N).filter (fun n => a n = d)).card : ℝ) / (N : ℝ))
      Filter.atTop
      (nhds (Real.logb 10 (1 + 1 / (d : ℝ))))

/-- Second half. -/
def H2 : Prop :=
  ∀ (d : ℕ), d % 2 ≠ 0 → 1 ≤ d → d ≤ 9 →
    Filter.Tendsto
      (fun N : ℕ => (((Finset.range N).filter (fun n => a n = d)).card : ℝ) / (N : ℝ))
      Filter.atTop
      (nhds (Real.logb 10 (1 + 1 / (d : ℝ))))

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a364837.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro d
  by_cases hc : d % 2 = 0
  · exact @h1 d hc
  · exact @h2 d hc

end OMA.R_oeis_a364837_R1
