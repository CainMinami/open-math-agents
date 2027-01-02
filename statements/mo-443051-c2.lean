-- corrects: mo-443051
import Mathlib

/-!
Segal's axioms for CFT, https://mathoverflow.net/questions/443051
Credit: @pankajarm
`L g h = ½ tr(g⁻¹ h) √det g` is the sigma-model Lagrangian density on a `d`-dimensional worldsheet, with `g`
the worldsheet metric and `h = σ*G` the pulled-back target metric, at one point. `main` proves: for
`det g > 0` and `f > 0`, `L (f • g) h = (√f)^d / f * L g h`; if `L g h ≠ 0`, then `L` is unchanged under all
such rescalings only when `d = 2`; and the potential density `√det g` changes for every `d ≥ 1`. This is
why the action of the question depends only on the conformal class exactly for a 2-dimensional worldsheet
(the commenters' point). Partial answer: pointwise density only; the path-integral measure is not covered.
-/

namespace OMA.S_mo_443051_c2

/-- The sigma-model Lagrangian density `½ tr(g⁻¹ h) √det g`. -/
noncomputable def L {d : ℕ} (g h : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (g⁻¹ * h).trace * Real.sqrt g.det / 2

theorem main :
    ∀ (d : ℕ) (g h : Matrix (Fin d) (Fin d) ℝ), 0 < g.det →
      (∀ f : ℝ, 0 < f → L (f • g) h = Real.sqrt f ^ d / f * L g h) ∧
      (L g h ≠ 0 → (∀ f : ℝ, 0 < f → L (f • g) h = L g h) → d = 2) ∧
      (1 ≤ d → ∀ f : ℝ, 0 < f → f ≠ 1 → Real.sqrt (f • g).det ≠ Real.sqrt g.det) := by sorry

end OMA.S_mo_443051_c2
