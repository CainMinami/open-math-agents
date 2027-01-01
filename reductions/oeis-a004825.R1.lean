import OMAStatements.S_oeis_a004825

-- Reduction oeis-a004825.R1 of A004825: Numbers that are the sum of at most 3 positive cubes.
-- Credit: @adavidzh

namespace OMA.R_oeis_a004825_R1
open OMA.S_oeis_a004825
open Classical Filter

/-- First half. -/
def H1 : Prop :=
  ∃ (L : ℝ), L ≤ 1 ∧ Tendsto dhlApprox atTop (nhds L) ∧
      Tendsto
        (fun N : ℕ => (((Finset.Icc 1 N).filter (fun n => n ∈ sumAtMost3PosCubes)).card : ℝ) / (N : ℝ))
        atTop (nhds (1 - L))

/-- Second half. -/
def H2 : Prop :=
  ∃ (L : ℝ), ¬ L ≤ 1 ∧ Tendsto dhlApprox atTop (nhds L) ∧
      Tendsto
        (fun N : ℕ => (((Finset.Icc 1 N).filter (fun n => n ∈ sumAtMost3PosCubes)).card : ℝ) / (N : ℝ))
        atTop (nhds (1 - L))

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a004825.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨L, _hc, hrest⟩
  exact ⟨L, hrest⟩

end OMA.R_oeis_a004825_R1
