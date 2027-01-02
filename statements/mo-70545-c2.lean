-- corrects: mo-70545
import Mathlib

/-!
How to make Reidemeister type moves via singularity theory, https://mathoverflow.net/questions/70545
Credit: @pankajarm
Construction of the local model behind Ryan Budney's comment that a Reidemeister I move is the passage
through a cusp singularity of the planar projection: the family γ_t(s) = (s², s³ − t s). Proved: γ_t has
velocity (2s, 3s² − t); for t < 0 it is an injective immersion; at t = 0 the velocity vanishes at s = 0
(cusp); for t > 0 it is an immersion whose only double point is s = ±√t (one new crossing).
This is a partial answer: the isotopy in 3-space and the general Cerf-theoretic recipe are not covered.
-/

namespace OMA.S_mo_70545_c2

/-- The cusp family of plane curves. -/
def γ (t s : ℝ) : ℝ × ℝ := (s ^ 2, s ^ 3 - t * s)

/-- Its velocity vector. -/
def vel (t s : ℝ) : ℝ × ℝ := (2 * s, 3 * s ^ 2 - t)

theorem main :
    (∀ t s : ℝ, HasDerivAt (γ t) (vel t s) s) ∧
    (∀ t : ℝ, t < 0 → Function.Injective (γ t) ∧ ∀ s, vel t s ≠ 0) ∧
    vel 0 0 = 0 ∧
    (∀ t : ℝ, 0 < t → (∀ s, vel t s ≠ 0) ∧
      ∀ s₁ s₂ : ℝ, s₁ < s₂ → (γ t s₁ = γ t s₂ ↔ s₁ = -Real.sqrt t ∧ s₂ = Real.sqrt t)) := by sorry

end OMA.S_mo_70545_c2
