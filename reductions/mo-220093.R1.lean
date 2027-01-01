import OMAStatements.S_mo_220093

-- Reduction mo-220093.R1 of Number of matrices with 'small' entries in integer matrix groups
-- Credit: @adavidzh

namespace OMA.R_mo_220093_R1
open OMA.S_mo_220093
open Filter
open scoped Topology

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 0 < n → ∀ G : Subgroup (IntegerMatrices n), G.FG →
      ∃ a : ℝ,
        Tendsto (fun b : ℕ => Real.log (matrixCount G b : ℝ) / Real.log (b : ℝ)) atTop (𝓝 a)

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 0 < n → ∀ G : Subgroup (IntegerMatrices n), G.FG →
      ∃ a : ℝ,
        Tendsto (fun b : ℕ => Real.log (matrixCount G b : ℝ) / Real.log (b : ℝ)) atTop (𝓝 a)

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_220093.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_mo_220093_R1
