import FormalConjectures.Wikipedia.InscribedSquare

namespace OMA.R_InscribedSquare_inscribed_square_problem_R3

/-- Similarity-invariance reduction: solving the inscribed square problem for Jordan curves
normalized by `γ 1 = 0` and `dist (γ 1) (γ (-1)) = 1` implies the general problem. -/
def H1 : Prop :=
  (∀ (γ : Circle → EuclideanSpace ℝ (Fin 2)),
      Topology.IsEmbedding γ → γ 1 = 0 → dist (γ 1) (γ (-1)) = 1 →
      ∃ t₁ t₂ t₃ t₄, InscribedSquare.IsRectangle (γ t₁) (γ t₂) (γ t₃) (γ t₄) 1) →
    ∀ (γ : Circle → EuclideanSpace ℝ (Fin 2)),
      Topology.IsEmbedding γ →
      ∃ t₁ t₂ t₃ t₄, InscribedSquare.IsRectangle (γ t₁) (γ t₂) (γ t₃) (γ t₄) 1

/-- The inscribed square problem for normalized Jordan curves with `γ 1 = 0` and
`dist (γ 1) (γ (-1)) = 1`. -/
def H2 : Prop :=
  ∀ (γ : Circle → EuclideanSpace ℝ (Fin 2)),
    Topology.IsEmbedding γ → γ 1 = 0 → dist (γ 1) (γ (-1)) = 1 →
    ∃ t₁ t₂ t₃ t₄, InscribedSquare.IsRectangle (γ t₁) (γ t₂) (γ t₃) (γ t₄) 1

theorem main : H1 → H2 → type_of% @InscribedSquare.inscribed_square_problem := by
  intro h1 h2
  exact h1 h2

end OMA.R_InscribedSquare_inscribed_square_problem_R3
