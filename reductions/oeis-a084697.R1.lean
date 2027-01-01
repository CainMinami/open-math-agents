import OMAStatements.S_oeis_a084697

-- Reduction oeis-a084697.R1 of A084697: a(1) = 2; for n >= 1, k>=1, a(n+1) = a(n) + k*n is the smallest such prime.
-- Credit: @adavidzh

namespace OMA.R_oeis_a084697_R1
open OMA.S_oeis_a084697
open Filter Topology

/-- First half. -/
def H1 : Prop :=
  ∃ (c : ℝ), c ≤ 1 ∧ 0 < c ∧
      Tendsto (fun n : ℕ => (a n : ℝ) / ((n : ℝ) ^ 2 * Real.log (n : ℝ))) atTop (𝓝 c)

/-- Second half. -/
def H2 : Prop :=
  ∃ (c : ℝ), ¬ c ≤ 1 ∧ 0 < c ∧
      Tendsto (fun n : ℕ => (a n : ℝ) / ((n : ℝ) ^ 2 * Real.log (n : ℝ))) atTop (𝓝 c)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a084697.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨c, _hc, hrest⟩
  exact ⟨c, hrest⟩

end OMA.R_oeis_a084697_R1
