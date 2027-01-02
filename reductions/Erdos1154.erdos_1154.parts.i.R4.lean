import FormalConjectures.ErdosProblems.«1154»

namespace OMA.R_Erdos1154_erdos_1154_parts_i_R4

open scoped ENNReal

/-- Endpoint Hausdorff dimensions `0` and `1` are both realized by subrings of `ℝ`. -/
def H1 : Prop :=
  (∃ R : Subring ℝ, dimH (R : Set ℝ) = 0) ∧
    (∃ R : Subring ℝ, dimH (R : Set ℝ) = 1)

/-- Every strictly interior Hausdorff dimension `a ∈ (0, 1)` is realized by a subring of `ℝ`. -/
def H2 : Prop :=
  ∀ a ∈ Set.Ioo (0 : ℝ≥0∞) 1, ∃ R : Subring ℝ, dimH (R : Set ℝ) = a

theorem main : H1 → H2 → type_of% @Erdos1154.erdos_1154.parts.i := by
  intro h1 h2 a ha
  rcases eq_or_lt_of_le ha.1 with rfl | hpos
  · exact h1.1
  · rcases eq_or_lt_of_le ha.2 with rfl | hlt
    · exact h1.2
    · exact h2 a ⟨hpos, hlt⟩

end OMA.R_Erdos1154_erdos_1154_parts_i_R4
