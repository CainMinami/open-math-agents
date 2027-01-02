import OMAStatements.S_oeis_a307743

-- Reduction oeis-a307743.R1 of A307743: a(n) = Sum_{k=1..n} A307742(k).
-- Credit: @adavidzh

namespace OMA.R_oeis_a307743_R1
open OMA.S_oeis_a307743

/-- First half. -/
def H1 : Prop :=
  ∃ (c : ℝ), c ≤ 1 ∧ (fun n : ℕ => |(a n : ℝ) - 2 * (n : ℝ) * (c + 1) / c|)
    =O[Filter.atTop] (fun n : ℕ => Real.sqrt (n : ℝ))

/-- Second half. -/
def H2 : Prop :=
  ∃ (c : ℝ), ¬ c ≤ 1 ∧ (fun n : ℕ => |(a n : ℝ) - 2 * (n : ℝ) * (c + 1) / c|)
    =O[Filter.atTop] (fun n : ℕ => Real.sqrt (n : ℝ))

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a307743.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨c, _hc, hrest⟩
  exact ⟨c, hrest⟩

end OMA.R_oeis_a307743_R1
