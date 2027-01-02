import OMAStatements.S_arxiv_2609_36133_c2

-- Reduction arxiv-2609.36133-c2.R1 of Among plane sets of unit area, the disc has the largest slicing cost
-- Splits Conjecture 5.1 into the disc value calculation (H1), the maximizing inequality V(G) <= V(D) (H2), and the equality characterization (H3).

namespace OMA.R_arxiv_2609_36133_c2_R1

open OMA.S_arxiv_2609_36133_c2
open Set MeasureTheory
open scoped ENNReal

/-- Exact slicing cost of the open unit-area disc. -/
def H1 : Prop :=
  slicingValue unitDisc = ENNReal.ofReal (2 / (3 * Real.sqrt Real.pi) * (1 + Real.log 4))

/-- Every bounded open set of unit area and finite perimeter has slicing cost at most V(D). -/
def H2 : Prop :=
  ∀ G : Set ℂ, IsOpen G → Bornology.IsBounded G → HasFinitePerimeter G → volume G = 1 →
    slicingValue G ≤ slicingValue unitDisc

/-- Equality holds only when G agrees with an open disc up to a set of area zero. -/
def H3 : Prop :=
  ∀ G : Set ℂ, IsOpen G → Bornology.IsBounded G → HasFinitePerimeter G → volume G = 1 →
    slicingValue G = slicingValue unitDisc →
      ∃ (c : ℂ) (r : ℝ), volume (symmDiff G (Metric.ball c r)) = 0

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2609_36133_c2.main := by
  intro h1 h2 h3
  exact ⟨h1, fun G hG1 hG2 hG3 hG4 => ⟨h2 G hG1 hG2 hG3 hG4, h3 G hG1 hG2 hG3 hG4⟩⟩

end OMA.R_arxiv_2609_36133_c2_R1
