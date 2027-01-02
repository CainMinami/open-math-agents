import OMAStatements.S_mo_416945

-- Reduction mo-416945.R1 of Are the $p$-adic digits of roots of unity equidistributed?
-- Credit: @adavidzh

namespace OMA.R_mo_416945_R1
open OMA.S_mo_416945

/-- First half. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (α : ℤ_[p]), p % 2 = 0 → (∃ k : ℕ, 0 < k ∧ α ^ k = 1) →
    α ≠ 1 → α ≠ -1 → ∀ b : ℕ, b < p →
      Filter.Tendsto
        (fun N : ℕ => (((Finset.range N).filter fun n => digit p α n = b).card : ℝ) / N)
        Filter.atTop (nhds (1 / p))

/-- Second half. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (α : ℤ_[p]), p % 2 ≠ 0 → (∃ k : ℕ, 0 < k ∧ α ^ k = 1) →
    α ≠ 1 → α ≠ -1 → ∀ b : ℕ, b < p →
      Filter.Tendsto
        (fun N : ℕ => (((Finset.range N).filter fun n => digit p α n = b).card : ℝ) / N)
        Filter.atTop (nhds (1 / p))

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_416945.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro p _inst1 α
  by_cases hc : p % 2 = 0
  · exact @h1 p _inst1 α hc
  · exact @h2 p _inst1 α hc

end OMA.R_mo_416945_R1
