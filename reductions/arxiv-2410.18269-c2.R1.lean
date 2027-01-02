import OMAStatements.S_arxiv_2410_18269_c2

-- Reduction arxiv-2410.18269-c2.R1 of The diameter of random spanning trees interpolating between the UST and the MST of the complete graph
-- Credit: @adavidzh

namespace OMA.R_arxiv_2410_18269_c2_R1
open OMA.S_arxiv_2410_18269_c2
open MeasureTheory Filter Topology

/-- First half. -/
def H1 : Prop :=
  ∀ (α : ℝ), α < 0 → 1 < α → α < 4 / 3 →
      ∃ a : ℝ, 1 / 3 < a ∧ a < 1 / 2 ∧
        ∀ ε : ℝ, 0 < ε →
          Tendsto (fun n : ℕ =>
            diamProb n ((n : ℝ) ^ α) ((n : ℝ) ^ (a - ε)) ((n : ℝ) ^ (a + ε))) atTop (𝓝 1)

/-- Second half. -/
def H2 : Prop :=
  ∀ (α : ℝ), ¬ (α < 0) → 1 < α → α < 4 / 3 →
      ∃ a : ℝ, 1 / 3 < a ∧ a < 1 / 2 ∧
        ∀ ε : ℝ, 0 < ε →
          Tendsto (fun n : ℕ =>
            diamProb n ((n : ℝ) ^ α) ((n : ℝ) ^ (a - ε)) ((n : ℝ) ^ (a + ε))) atTop (𝓝 1)

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2410_18269_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro α
  by_cases hc : α < 0
  · exact @h1 α hc
  · exact @h2 α hc

end OMA.R_arxiv_2410_18269_c2_R1
