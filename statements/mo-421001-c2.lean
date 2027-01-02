-- corrects: mo-421001
import Mathlib

/-!
Is a Riccati BSDE explicitly solvable?, https://mathoverflow.net/questions/421001
Credit: @pankajarm
Uniqueness in the deterministic case: for `C > 0`, continuous `a`, `A t = ∫_0^t a`, every
function `X` that is nonzero and solves `X' = C X (a + X)` on `[t₀, T)` with `X t → ∞` as
`t → T⁻` equals `exp (C A t) / (C ∫_t^T exp (C A s) ds)` on `[t₀, T)`. So the asker's formula is
the only blow-up solution (via `Y = 1/X`, which solves a linear ODE).
Partial answer: the stochastic case (random adapted `a`, the process `Z`) is not covered.
-/

namespace OMA.S_mo_421001_c2

open Filter Topology

/-- `A t = ∫_0^t a s ds`. -/
noncomputable def A (a : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, a s

theorem main : ∀ (C T t₀ : ℝ) (a X : ℝ → ℝ), 0 < C → Continuous a →
    (∀ t ∈ Set.Ico t₀ T, X t ≠ 0 ∧ HasDerivAt X (C * X t * (a t + X t)) t) →
    Tendsto X (𝓝[<] T) atTop →
    ∀ t ∈ Set.Ico t₀ T,
      X t = Real.exp (C * A a t) / (C * ∫ s in t..T, Real.exp (C * A a s)) := by sorry

end OMA.S_mo_421001_c2
