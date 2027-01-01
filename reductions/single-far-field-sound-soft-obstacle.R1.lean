import OMAStatements.S_single_far_field_sound_soft_obstacle

-- Reduction single-far-field-sound-soft-obstacle.R1 of Determine a smooth sound-soft obstacle from one far-field pattern
-- Credit: @adavidzh

namespace OMA.R_single_far_field_sound_soft_obstacle_R1
open OMA.S_single_far_field_sound_soft_obstacle
open Filter Topology Asymptotics Laplacian
open scoped ContDiff

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℝ) (d : E3), k < 0 → 0 < k → ‖d‖ = 1 →
      ∀ (D₁ D₂ : Set E3) (u₁ u₂ : E3 → ℂ) (A₁ A₂ : E3 → ℂ),
        IsObstacle D₁ → IsObstacle D₂ →
        IsTotalField k d D₁ u₁ → IsTotalField k d D₂ u₂ →
        (∀ w : E3, ‖w‖ = 1 → HasFarField k (fun x => u₁ x - planeWave k d x) w (A₁ w)) →
        (∀ w : E3, ‖w‖ = 1 → HasFarField k (fun x => u₂ x - planeWave k d x) w (A₂ w)) →
        (∀ w : E3, ‖w‖ = 1 → A₁ w = A₂ w) →
        D₁ = D₂

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℝ) (d : E3), ¬ (k < 0) → 0 < k → ‖d‖ = 1 →
      ∀ (D₁ D₂ : Set E3) (u₁ u₂ : E3 → ℂ) (A₁ A₂ : E3 → ℂ),
        IsObstacle D₁ → IsObstacle D₂ →
        IsTotalField k d D₁ u₁ → IsTotalField k d D₂ u₂ →
        (∀ w : E3, ‖w‖ = 1 → HasFarField k (fun x => u₁ x - planeWave k d x) w (A₁ w)) →
        (∀ w : E3, ‖w‖ = 1 → HasFarField k (fun x => u₂ x - planeWave k d x) w (A₂ w)) →
        (∀ w : E3, ‖w‖ = 1 → A₁ w = A₂ w) →
        D₁ = D₂

theorem main : H1 → H2 →
    type_of% @OMA.S_single_far_field_sound_soft_obstacle.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k d
  by_cases hc : k < 0
  · exact @h1 k d hc
  · exact @h2 k d hc

end OMA.R_single_far_field_sound_soft_obstacle_R1
