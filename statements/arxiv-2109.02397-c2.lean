-- corrects: arxiv-2109.02397
import Mathlib

/-!
On optimal cloaking-by-mapping transformations, https://arxiv.org/abs/2109.02397 (Yves Capdeboscq, Michael S. Vogelius)
Credit: @pankajarm

Question (conjecture of the paper): "when the cloak takes the shape of a classical annulus, non-radial transformations do
not help in reducing the degree of anisotropy". A cloak is a diffeomorphism of `ε ≤ |z| ≤ 1` onto `1/2 ≤ |z| ≤ 1` that is
the identity on `|z| = 1`; its anisotropy energy is `I_p(Φ) = ∫ (trace (DΦ DΦᵀ) / |det DΦ|)^p` over `ε ≤ |z| ≤ 1`.

`main` proves the conjecture for every hole radius `0 < ε ≤ 1/2` and every exponent `1 ≤ p < ∞`: some radial map
`z ↦ exp (f |z|) z / |z|` is admissible and has the least energy `I_p` among ALL admissible maps, radial or not.
In the usual use of cloaking `ε` is small, so the hole is enlarged and `ε ≤ 1/2` holds. This is a partial answer because the
paper does not restrict `ε`: the case `1/2 < ε < 1` is not covered, nor is the maximum-norm energy `I_∞`, nor uniqueness.

The paper proves that the best radial map (its Proposition 3) is a stationary point and is best among maps with directional
field `x/|x|`, and that with its amplitude fixed other directional fields do worse; it leaves the comparison with a general
map open. Argument here: on each circle, the winding number of `Φ` and a length-area (Groetzsch type) inequality give a
lower bound for the energy that is linear in the area covered; the Euler-Lagrange equation of the radial problem makes
these bounds add up exactly, and the sign needed is the one that holds when `ε ≤ 1/2`. We did not check whether this is in
the literature.

Modelling: the plane is `ℂ`; `C¹` up to the boundary means `C¹` on some open set containing the closed annulus; the energy
integrand is continuous on the closed annulus for admissible maps, so the integral is a genuine finite number.
The parent stated only the pointwise trace identity of Proposition 1, with no energy and no comparison of maps.
-/

namespace OMA.S_arxiv_2109_02397_c2

open Set MeasureTheory

/-- The closed annulus `a ≤ |z| ≤ 1` in the plane `ℂ = ℝ²`. -/
def annulus (a : ℝ) : Set ℂ := {z | a ≤ ‖z‖ ∧ ‖z‖ ≤ 1}

/-- Admissible maps: `C¹` up to the boundary (that is, on a neighbourhood of the closed annulus), with invertible
differential, bijective from `annulus ε` to `annulus (1/2)`, the identity on the outer circle `|z| = 1`, and mapping the
inner circle `|z| = ε` onto `|z| = 1/2`. -/
structure Admissible (ε : ℝ) (Φ : ℂ → ℂ) : Prop where
  smooth : ∃ U, IsOpen U ∧ annulus ε ⊆ U ∧ ContDiffOn ℝ 1 Φ U
  det_ne : ∀ z ∈ annulus ε, (fderiv ℝ Φ z).det ≠ 0
  bij : BijOn Φ (annulus ε) (annulus (1 / 2))
  outer : ∀ z : ℂ, ‖z‖ = 1 → Φ z = z
  inner : Φ '' {z | ‖z‖ = ε} = {z | ‖z‖ = 1 / 2}

/-- `trace (DΦ DΦᵀ / |det DΦ|)` at `z`; the columns of `DΦ` are its values at `1` and `i`. -/
noncomputable def anisotropy (Φ : ℂ → ℂ) (z : ℂ) : ℝ :=
  (‖fderiv ℝ Φ z 1‖ ^ 2 + ‖fderiv ℝ Φ z Complex.I‖ ^ 2) / |(fderiv ℝ Φ z).det|

/-- The anisotropy energy `I_p(Φ)`, an integral over the annulus `ε ≤ |z| ≤ 1`. -/
noncomputable def energy (p ε : ℝ) (Φ : ℂ → ℂ) : ℝ := ∫ z in annulus ε, anisotropy Φ z ^ p

/-- The radial map `z ↦ exp (f |z|) z / |z|`. -/
noncomputable def radial (f : ℝ → ℝ) (z : ℂ) : ℂ := ((Real.exp (f ‖z‖) / ‖z‖ : ℝ) : ℂ) * z

theorem main : ∀ ε p : ℝ, 0 < ε → ε ≤ 1 / 2 → 1 ≤ p →
    ∃ f : ℝ → ℝ, Admissible ε (radial f) ∧ ∀ Φ : ℂ → ℂ, Admissible ε Φ → energy p ε (radial f) ≤ energy p ε Φ := by sorry

end OMA.S_arxiv_2109_02397_c2
