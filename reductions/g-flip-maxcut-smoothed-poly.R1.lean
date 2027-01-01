import OMAStatements.S_g_flip_maxcut_smoothed_poly

-- Reduction g-flip-maxcut-smoothed-poly.R1 of Polynomial smoothed complexity of FLIP for Max-Cut
-- Credit: @adavidzh

namespace OMA.R_g_flip_maxcut_smoothed_poly_R1
open OMA.S_g_flip_maxcut_smoothed_poly
open MeasureTheory

/-- First half. -/
def H1 : Prop :=
  ∃ (C : ℝ), C ≤ 1 ∧ ∃ (a b : ℕ), 0 < C ∧ 0 < a ∧ 0 < b ∧
      ∀ (n m : ℕ) (E : Edges n m), 1 ≤ n → Simple E →
      ∀ (φ : ℝ) (f : Fin m → ℝ → ℝ), 1 / 2 ≤ φ → (∀ i, Density φ (f i)) →
        (∫ w, (longest E w : ℝ) ∂law f) ≤ C * ((n : ℝ) + 1) ^ a * (1 + φ) ^ b

/-- Second half. -/
def H2 : Prop :=
  ∃ (C : ℝ), ¬ C ≤ 1 ∧ ∃ (a b : ℕ), 0 < C ∧ 0 < a ∧ 0 < b ∧
      ∀ (n m : ℕ) (E : Edges n m), 1 ≤ n → Simple E →
      ∀ (φ : ℝ) (f : Fin m → ℝ → ℝ), 1 / 2 ≤ φ → (∀ i, Density φ (f i)) →
        (∫ w, (longest E w : ℝ) ∂law f) ≤ C * ((n : ℝ) + 1) ^ a * (1 + φ) ^ b

theorem main : H1 → H2 →
    type_of% @OMA.S_g_flip_maxcut_smoothed_poly.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨C, _hc, hrest⟩
  exact ⟨C, hrest⟩

end OMA.R_g_flip_maxcut_smoothed_poly_R1
