import FormalConjectures.Wikipedia.InscribedSquare

namespace OMA.R_InscribedSquare_inscribed_rectangle_problem_R3

/-- Aspect-ratio duality: cyclic permutation `(a, b, c, d) ↦ (b, c, d, a)` inverts the aspect
ratio of an inscribed rectangle, reducing arbitrary positive ratios to `1 ≤ r`. -/
def H1 : Prop :=
  ∀ (a b c d : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r →
    InscribedSquare.IsRectangle a b c d r⁻¹ → InscribedSquare.IsRectangle b c d a r

/-- The inscribed rectangle problem restricted to aspect ratios `1 ≤ r`. -/
def H2 : Prop :=
  ∀ (γ : Circle → EuclideanSpace ℝ (Fin 2)),
    Topology.IsEmbedding γ → ∀ r : ℝ, 1 ≤ r →
    ∃ t₁ t₂ t₃ t₄, InscribedSquare.IsRectangle (γ t₁) (γ t₂) (γ t₃) (γ t₄) r

theorem main : H1 → H2 → type_of% @InscribedSquare.inscribed_rectangle_problem := by
  intro h1 h2 γ hγ r hr
  by_cases hge : 1 ≤ r
  · exact h2 γ hγ r hge
  · have hlt : r < 1 := lt_of_not_ge hge
    have hinv_ge : 1 ≤ r⁻¹ := (one_le_inv₀ hr).mpr hlt.le
    obtain ⟨t₁, t₂, t₃, t₄, hrect⟩ := h2 γ hγ r⁻¹ hinv_ge
    exact ⟨t₂, t₃, t₄, t₁, h1 (γ t₁) (γ t₂) (γ t₃) (γ t₄) r hr hrect⟩

end OMA.R_InscribedSquare_inscribed_rectangle_problem_R3
