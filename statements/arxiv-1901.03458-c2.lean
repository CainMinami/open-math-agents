-- corrects: arxiv-1901.03458
import Mathlib

/-!
Monotonicity of entropy for real quadratic rational maps, https://arxiv.org/abs/1901.03458
Credit: @Harry-Jing

The paper (K. Filom) asks whether the level sets (isentropes) of the real entropy function on the moduli
space of real quadratic rational maps are connected. It conjectures that they are connected in the unimodal
region (Conjecture 1.3), and that the level sets of the restriction to the `(+-+)`-bimodal region can be
disconnected (Conjecture 1.4). This edition states the second conjecture itself, with its true answer: there
is an entropy value `c` strictly between `0` and `log 2` whose level set in the closed `(+-+)`-bimodal region
of the moduli space is not connected. The result is due to K. Filom and K. Pilgrim, On the non-monotonicity
of entropy for a class of real quadratic rational maps, https://arxiv.org/abs/1910.04705 (J. Mod. Dyn. 16
(2020), 225-254).

The earlier statement was only Lemma 2.5 of the paper (negative Schwarzian derivative), an auxiliary
lemma that says nothing about entropy or its level sets.

NOT covered: Conjecture 1.3 (connectedness in the unimodal region), the connectedness theorem proved in the
paper (Theorem 1.2), and the stronger form of the theorem of Filom and Pilgrim (every entropy value in an
explicit interval has a disconnected level set; here one value is asserted to exist).

Conventions, all taken from the paper (Sections 2 and 4).
* A real quadratic rational map with real critical points and a real fixed point of multiplier `μ ≠ 0`
  is conjugate over `ℝ` to `x ↦ 2 μ x (t x + 2) / (μ² x² + (t x + 2)²)` with `μ t ≥ 0`. This map has a fixed
  point of multiplier `μ` at `0`, its critical values are `-1` and `1`, and the image of the real circle
  is the interval `[-1, 1]`. The only classes with real critical points that are missed are those of
  `z² + c` with `c > 1/4`, which are not `(+-+)`-bimodal. Different `(μ, t)` may give the same class.
* The real entropy is the topological entropy of the restriction to the image `[-1, 1]` of the circle, which
  the paper notes is equal to the entropy on the whole circle; it is Mathlib's `Dynamics.coverEntropy`, with
  values in `EReal`.
* The moduli space is the plane with coordinates `σ₁, σ₂`, the first two elementary symmetric functions of
  the multipliers of the three fixed points; `moduliPoint` is the explicit map `F` of Section 4.
* `t ≠ 0` removes the symmetry locus, on which the entropy is not single valued; the paper removes it too.
* As in the paper the region is closed: a critical point may be an endpoint of `[-1, 1]`.
-/

namespace OMA.S_arxiv_1901_03458_c2

/-- The normal form of a real quadratic rational map with real critical points: a fixed point of multiplier
`μ` at `0`, critical values `-1` and `1`, image of the real circle equal to `[-1, 1]`. -/
noncomputable def normalForm (μ t : ℝ) (x : ℝ) : ℝ :=
  2 * μ * x * (t * x + 2) / (μ ^ 2 * x ^ 2 + (t * x + 2) ^ 2)

/-- The real entropy: the topological entropy of the map restricted to the image `[-1, 1]` of the circle. -/
noncomputable def realEntropy (μ t : ℝ) : EReal :=
  Dynamics.coverEntropy (normalForm μ t) (Set.Icc (-1) 1)

/-- The point `(σ₁, σ₂)` of the real moduli space `M₂(ℝ) = ℝ²` given by the class of `normalForm μ t`. -/
noncomputable def moduliPoint (μ t : ℝ) : ℝ × ℝ :=
  (μ - 2 + 4 / μ - t ^ 2 / μ,
    (μ + 1 / μ) * (μ - 2 + 4 / μ - t ^ 2 / μ) - (μ ^ 2 + 2 / μ))

/-- The interval map `f` on `[-1, 1]` is `(+-+)`-bimodal: it has two critical points `c₁ < c₂` in the
interval and it is decreasing exactly on the middle lap between them (for the quadratic rational maps
considered here it is then increasing on both sides, since there are no other critical points). -/
def IsPlusMinusPlus (f : ℝ → ℝ) : Prop :=
  ∃ c₁ c₂ : ℝ, -1 ≤ c₁ ∧ c₁ < c₂ ∧ c₂ ≤ 1 ∧ deriv f c₁ = 0 ∧ deriv f c₂ = 0 ∧
    StrictAntiOn f (Set.Icc c₁ c₂)

/-- The level set at height `c` of the restriction of the real entropy function to the
`(+-+)`-bimodal region of the moduli space, as a subset of the plane `M₂(ℝ) = ℝ²`. -/
def bimodalIsentrope (c : ℝ) : Set (ℝ × ℝ) :=
  {σ | ∃ μ t : ℝ, 0 < μ * t ∧ IsPlusMinusPlus (normalForm μ t) ∧ moduliPoint μ t = σ ∧
    realEntropy μ t = c}

theorem main : ∃ c : ℝ, 0 < c ∧ c < Real.log 2 ∧ ¬ IsPreconnected (bimodalIsentrope c) := by
  sorry

end OMA.S_arxiv_1901_03458_c2
