import OMAStatements.S_mo_352588

-- Reduction mo-352588.R1 of Distribution of partial quotients of $\sqrt{d}$ with $X < d \leq 2X$
-- Credit: @adavidzh

namespace OMA.R_mo_352588_R1
open OMA.S_mo_352588
open Filter

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → 1 ≤ k →
    ∃ f : ℝ, f ∈ Set.Icc (0 : ℝ) 1 ∧ Tendsto (frequency k) atTop (nhds f)

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → 1 ≤ k →
    ∃ f : ℝ, f ∈ Set.Icc (0 : ℝ) 1 ∧ Tendsto (frequency k) atTop (nhds f)

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_352588.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_mo_352588_R1
