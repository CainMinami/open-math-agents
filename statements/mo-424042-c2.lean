-- corrects: mo-424042
import Mathlib

/-!
Asymptotic for spectral gap for irreps, https://mathoverflow.net/questions/424042
Credit: @pankajarm

This is a partial answer: it reduces the gap to a Kazhdan-type constant. For isometries `U = T(A)`,
`V = T(B)` of a nonzero complex inner product space, put
`D x = ‖x - Ux‖² + ‖x - Vx‖² + ‖Ux - Vx‖²` and `κ = inf_{‖x‖=1} D x`. Then
`κ/6 ≤ Δ = 3 - ‖1 + U + V‖ ≤ κ/3`, so `Δ_d` has the same order as the squared Kazhdan constant
of `(A, B)` in `T`. Not covered: an explicit lower bound `φ(d)` for that constant.
-/

namespace OMA.S_mo_424042_c2

/-- The displacement of `x` under `1, U, V`. -/
noncomputable def D {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U V : E →L[ℂ] E) (x : E) : ℝ :=
  ‖x - U x‖ ^ 2 + ‖x - V x‖ ^ 2 + ‖U x - V x‖ ^ 2

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]
    (U V : E →L[ℂ] E), (∀ x, ‖U x‖ = ‖x‖) → (∀ x, ‖V x‖ = ‖x‖) →
    (∀ κ : ℝ, (∀ x, κ * ‖x‖ ^ 2 ≤ D U V x) → κ / 6 ≤ 3 - ‖1 + U + V‖) ∧
    (∀ x, ‖x‖ = 1 → 3 - ‖1 + U + V‖ ≤ D U V x / 3) := by
  sorry

end OMA.S_mo_424042_c2
