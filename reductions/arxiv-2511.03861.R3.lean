import OMAStatements.S_arxiv_2511_03861

-- Reduction arxiv-2511.03861.R3 of Ternary Digits of Powers of Two
-- Credit: @adavidzh

namespace OMA.R_arxiv_2511_03861_R3
open OMA.S_arxiv_2511_03861
open Filter

/-- First half. -/
def H1 : Prop :=
  ∀ (d : Fin 3), Nonempty (Fin 3) → Tendsto (ternaryFrequency d) atTop (nhds (1 / 3 : ℝ))

/-- Second half. -/
def H2 : Prop :=
  ∀ (d : Fin 3), ¬ Nonempty (Fin 3) → Tendsto (ternaryFrequency d) atTop (nhds (1 / 3 : ℝ))

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2511_03861.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro d
  by_cases hc : Nonempty (Fin 3)
  · exact @h1 d hc
  · exact @h2 d hc

end OMA.R_arxiv_2511_03861_R3
