-- corrects: mo-432233
import Mathlib

/-!
Questions about article "Ordinary differential equations, transport theory and Sobolev spaces" by DiPerna-Lions, https://mathoverflow.net/questions/432233
Credit: @pankajarm
This is a partial answer: it treats the second question for classical solutions of fields
with characteristics, and for the fourth one only the last step at p = 2, from continuity of the norm to continuity of u.
(1) Direct proof of the sup bound, without passing through L^p: let u be a differentiable solution of
∂_t u - b·∇u + c u = 0 for a time dependent field b, and suppose every point (t, x), t ≥ 0, is reached by a
characteristic γ' = -b(s, γ), γ(t) = x on [0, t]. If |u(0, ·)| ≤ A and |c u|(s, ·) ≤ M(s) with M integrable on [0, t],
then |u(t, x)| ≤ A + ∫_0^t M for every x.
(2) In a real Hilbert space (for instance L²) a path on a set I is continuous if and only if it is weakly continuous and
its norm is continuous; this is how continuity of the norm gives u ∈ C([0,T]; L²).
That the equation makes u weakly continuous, weak solutions, 1 ≤ p ≠ 2, and the questions on page 512, on weak compactness in L¹ and on L⁰ are not covered.
-/

namespace OMA.S_mo_432233_c2

/-- `u` is a differentiable solution of `∂_t u - b·∇u + c u = 0` at all times `t ≥ 0`. -/
def IsClassicalSolution {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : ℝ → E → E) (c : ℝ → E → ℝ) (u : ℝ × E → ℝ) : Prop :=
  Differentiable ℝ u ∧
    ∀ t : ℝ, 0 ≤ t → ∀ x : E,
      fderiv ℝ u (t, x) (1, 0) - fderiv ℝ u (t, x) (0, b t x) + c t x * u (t, x) = 0

/-- Every point `(t, x)` with `t ≥ 0` is reached by a characteristic defined on `[0, t]`. -/
def HasCharacteristics {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : ℝ → E → E) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ x : E, ∃ γ : ℝ → E, γ t = x ∧
    ∀ s ∈ Set.Icc 0 t, HasDerivWithinAt γ (-b s (γ s)) (Set.Icc 0 t) s

theorem main :
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (b : ℝ → E → E) (c : ℝ → E → ℝ) (u : ℝ × E → ℝ),
      HasCharacteristics b → IsClassicalSolution b c u →
      ∀ (A : ℝ) (M : ℝ → ℝ) (t : ℝ), 0 ≤ t →
        (∀ x, |u (0, x)| ≤ A) →
        (∀ s ∈ Set.Icc 0 t, ∀ x, |c s x * u (s, x)| ≤ M s) →
        IntervalIntegrable M MeasureTheory.volume 0 t →
        ∀ x, |u (t, x)| ≤ A + ∫ s in (0 : ℝ)..t, M s) ∧
    (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (I : Set ℝ) (u : ℝ → H),
      ContinuousOn u I ↔
        (∀ h : H, ContinuousOn (fun t => inner ℝ (u t) h) I) ∧ ContinuousOn (fun t => ‖u t‖) I) := by sorry

end OMA.S_mo_432233_c2
