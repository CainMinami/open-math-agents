-- corrects: mo-312087
import Mathlib

/-!
Residues and Gysin long exact for open varieties, https://mathoverflow.net/questions/312087
Credit: @pankajarm
lore asks whether the residue/tube relation survives when `X` is not projective, "because everything seems very
local". Here only the simplest local case is settled, in complex dimension one: for an arbitrary open `X ⊆ ℂ`
(no compactness), `w ∈ X`, a holomorphic `f` on `X` and the form `f(z)/(z-w) dz`, with at most a simple pole along
`D = {w}`, every circle `|z - w| = r` whose closed disc `|z - w| ≤ r` lies in `X` gives the integral `2πi · f(w)`,
independently of `r`; this is nonzero exactly when the residue `f(w)` is; and circles (around any centre) whose
closed disc lies in `X \ {w}` give zero.
Background result: it does not prove the de Rham residue/Gysin comparison in higher dimension, nor supply the
reference asked for (Dan Petersen's comment names Herrera-Lieberman, and Liviu Nicolaescu's answer gives the
topological Gysin argument).
-/

open Complex Metric

namespace OMA.S_mo_312087_c2

theorem main : ∀ (X : Set ℂ) (f : ℂ → ℂ) (w : ℂ), IsOpen X → w ∈ X →
    DifferentiableOn ℂ f X →
    (∀ r : ℝ, 0 < r → closedBall w r ⊆ X →
      (∮ z in C(w, r), (z - w)⁻¹ • f z) = (2 * Real.pi * Complex.I) • f w) ∧
    (∀ r : ℝ, 0 < r → closedBall w r ⊆ X →
      ((∮ z in C(w, r), (z - w)⁻¹ • f z) = 0 ↔ f w = 0)) ∧
    (∀ (w' : ℂ) (r : ℝ), 0 < r → closedBall w' r ⊆ X \ {w} →
      (∮ z in C(w', r), (z - w)⁻¹ • f z) = 0) := by
  sorry

end OMA.S_mo_312087_c2
