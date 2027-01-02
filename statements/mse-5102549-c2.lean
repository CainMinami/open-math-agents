-- corrects: mse-5102549
import Mathlib

/-!
Is there a Jordan curve that approximates a circle, so that any square inscribed in the curve must be tiny?
https://math.stackexchange.com/questions/5102549
Credit: @pankajarm

Partial answer: no such curve exists among the curves with the symmetry of a rectangle or of a square. Let
`γ : S¹ → ℂ` be continuous with `|γ(z) - z| ≤ ε` for all `z`, where `ε < 1`. Suppose the image of `γ` is invariant
under the reflections in two perpendicular lines through `0` (spanned by a unit vector `u` and by `i u`), or under
the rotation by 90 degrees about `0`. Then `γ(S¹)` has an inscribed square of side at least `√2 (1 - ε)`, nearly the
side `√2` of a square inscribed in the unit circle. No regularity is assumed, so the curve may be as jagged as one
likes at small scale; injectivity is not needed. Curves without such a symmetry are not treated and stay open here.
-/

namespace OMA.S_mse_5102549_c2

/-- `K` contains the four vertices of a square of side `a`: the vertices are `p`, `p + s`, `p + s + i s`, `p + i s`
with `|s| = a`. -/
def HasInscribedSquare (K : Set ℂ) (a : ℝ) : Prop :=
  ∃ p s : ℂ, ‖s‖ = a ∧ p ∈ K ∧ p + s ∈ K ∧ p + s + Complex.I * s ∈ K ∧ p + Complex.I * s ∈ K

/-- The reflection of the plane in the line through `0` spanned by the unit vector `u`. -/
noncomputable def reflect (u : Circle) (z : ℂ) : ℂ := (u : ℂ) ^ 2 * (starRingEnd ℂ) z

theorem main : ∀ (ε : ℝ) (γ : Circle → ℂ), ε < 1 → Continuous γ → (∀ z : Circle, ‖γ z - z‖ ≤ ε) →
    ((∃ u : Circle, (∀ z ∈ Set.range γ, reflect u z ∈ Set.range γ) ∧
        (∀ z ∈ Set.range γ, -reflect u z ∈ Set.range γ)) ∨
      (∀ z ∈ Set.range γ, Complex.I * z ∈ Set.range γ)) →
    ∃ a : ℝ, √2 * (1 - ε) ≤ a ∧ HasInscribedSquare (Set.range γ) a := by sorry

end OMA.S_mse_5102549_c2
