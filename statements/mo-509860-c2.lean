-- corrects: mo-509860
import Mathlib

/-!
Smooth unknotting of noncompact manifolds in high codimension, https://mathoverflow.net/questions/509860
Credit: @pankajarm
This is a partial answer: it settles only dimension `n = 0`. Every connected smooth `0`-manifold is a
point (charts land in `ℝ⁰`), and any two maps of it into `ℝᵐ`, for every `m`, are smoothly ambient
isotopic by the translations `x ↦ x + t • (g p - f p)`. Dimensions `n ≥ 1`, where the question asks for
`α(n)` (e.g. `2n + 1`), are not covered. Conventions for ambient isotopy follow the parent statement.
-/

namespace OMA.S_mo_509860_c2

open scoped Manifold ContDiff

abbrev Rn (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-- `f` and `g` are smoothly ambient isotopic in `ℝ^m`. -/
def AmbientIsotopic {N : Type} {m : ℕ} (f g : N → Rn m) : Prop :=
  ∃ H K : ℝ × Rn m → Rn m, ContDiff ℝ ∞ H ∧ ContDiff ℝ ∞ K ∧
    (∀ t x, H (t, K (t, x)) = x ∧ K (t, H (t, x)) = x) ∧
    (∀ x, H (0, x) = x) ∧ ∀ p, H (1, f p) = g p

theorem main : ∀ (N : Type) [TopologicalSpace N] [ConnectedSpace N] [ChartedSpace (Rn 0) N]
    (m : ℕ) (f g : N → Rn m), Subsingleton N ∧ AmbientIsotopic f g := by sorry

end OMA.S_mo_509860_c2
