-- corrects: arxiv-2201.04832
import Mathlib

/-!
On spectral gaps of growth-fragmentation semigroups in higher moment spaces, https://arxiv.org/abs/2201.04832
Credit: @Harry-Jing

What the source asks. Mokhtar-Kharroubi and Banasiak study the growth-fragmentation equation
`u_t + (r u)_x + a u = ∫_x^∞ a(y) b(x,y) u(y,t) dy` on `(0,∞)`. For fully singular growth rates,
`∫_0^1 1/r = ∫_1^∞ 1/r = ∞`, and a fragmentation rate `a` that is unbounded at zero and at infinity,
they prove (last theorem of the section on the second construction) that the governing positive
`C_0`-semigroup has a spectral gap in `X_α = L¹(x^α dx)`, `α > 1`, and they say that the existence
of a spectral gap in `X_{0,α} = L¹((1+x)^α dx)` under the same assumption on `r` is an open problem
(introduction, the paragraphs on `X_{0,α}`, and the remark on the open problem).

What this edition states. It is the question itself, read as: does the spectral gap theorem of `X_α`
carry over to `X_{0,α}`? The answer is no in general, in a strong form, by a counterexample inside
the class of coefficients over which the question quantifies. There are
coefficients `r, a, b`, the same for every `α > 1`, that satisfy all the standing assumptions of the
paper and all the hypotheses of its spectral gap theorem in `X_α`, together with the bound on
`∫_0^y (1+x)^α b(x,y) dx` used in `X_{0,α}`, and for which no positive `C_0`-semigroup on `X_{0,α}`
governs the equation at all. A spectral gap is a property of such a semigroup, so there is none.
The coefficients of the proof are `r(x) = x`, `a(x) = x^(-1/2) + x` and the homogeneous binary kernel
`b(x,y) = 2/y` for `0 < x < y`.

Whose result. The question is from the paper; the counterexample and its proof are the
contribution of this edition, they are not in the paper. The paper only notes that its own
sufficient condition for generation fails in `X_{0,α}` when `a` is unbounded near zero, and
suggests that a semigroup in a generalized sense, whose generator is the closure of `T + B`, is
still available there; the theorem shows that this is not so for every such `a`.

What is NOT covered. The theorem does not say that a spectral gap is impossible for every choice of
coefficients: rates `a` that are bounded near zero (where the semigroup exists in `X_{0,α}`) and
rates for which a semigroup in `X_{0,α}` happens to exist although `a` is unbounded near zero are
not treated. The separate conjecture about `X_α` with `a` bounded near zero is not treated either.

The earlier statement was the monotonicity and convexity of normalized kernel moments, an
auxiliary proposition of the paper, not the open problem.

Conventions. Functions are defined on `ℝ` and only their values on `(0,∞)` matter. `X α` is the real
`L¹` space of the measure `(1+x)^α dx` on `(0,∞)`. A family `V t` is indexed by real `t`, and only
`t ≥ 0` is constrained. That `V` governs the equation is expressed by: the generator of `V` extends
`u ↦ -(r u)' - a u + B u` on the functions `u` with compact support in `(0,∞)` such that `r u` is
continuously differentiable. This is implied by every notion in the paper (generator `T + B`, or
closure of `T + B`), so that the nonexistence is as strong as possible.
-/

namespace OMA.S_arxiv_2201_04832_c2

open MeasureTheory Set Filter Topology

/-- The measure `(1+x)^α dx` on the half line `(0,∞)`. -/
noncomputable def momentMeasure (α : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun x => ENNReal.ofReal ((1 + x) ^ α)

/-- The moment space `X_{0,α} = L¹((0,∞); (1+x)^α dx)` of the paper. -/
abbrev X (α : ℝ) : Type := Lp ℝ 1 (momentMeasure α)

/-- The assumptions of the paper on the growth rate `r`, the total fragmentation rate `a` and the
fragmentation kernel `b`: the standing ones, the fully singular growth condition, and the
hypotheses of the spectral gap theorem in `X_α`, together with the kernel bound in `X_{0,α}`. -/
structure Hypotheses (α : ℝ) (r a : ℝ → ℝ) (b : ℝ → ℝ → ℝ) : Prop where
  /-- `r` is continuous on `(0,∞)`. -/
  r_cont : ContinuousOn r (Ioi 0)
  /-- `r` is positive on `(0,∞)`. -/
  r_pos : ∀ x, 0 < x → 0 < r x
  /-- `∫_0^1 1/r = ∞`. -/
  r_zero : ¬ IntegrableOn (fun x => 1 / r x) (Ioc 0 1)
  /-- `∫_1^∞ 1/r = ∞`. -/
  r_top : ¬ IntegrableOn (fun x => 1 / r x) (Ioi 1)
  /-- `sup_{x>0} r(x)/x < ∞`. -/
  r_growth : ∃ C : ℝ, ∀ x, 0 < x → r x / x ≤ C
  /-- `a` is locally integrable on `(0,∞)`. -/
  a_loc : LocallyIntegrableOn a (Ioi 0)
  /-- `a` is positive on `(0,∞)`. -/
  a_pos : ∀ x, 0 < x → 0 < a x
  /-- `a` tends to infinity at zero. -/
  a_zero : Tendsto a (𝓝[>] 0) atTop
  /-- `a` tends to infinity at infinity. -/
  a_top : Tendsto a atTop atTop
  /-- The kernel is measurable. -/
  b_meas : Measurable (Function.uncurry b)
  /-- The kernel is positive for `0 < x < y`; with the positivity of `a` this gives both of the
  alternative irreducibility conditions of the paper. -/
  b_pos : ∀ x y, 0 < x → x < y → 0 < b x y
  /-- Daughters are smaller than parents. -/
  b_zero : ∀ x y, y ≤ x → b x y = 0
  /-- Conservation of mass, `∫_0^y x b(x,y) dx = y`. -/
  b_mass : ∀ y, 0 < y → ∫ x in Ioo 0 y, x * b x y = y
  /-- The generation condition in `X_α`, in a uniform form: the normalized moment
  `n_α(y)/y^α` stays below a constant smaller than one. -/
  b_moment : ∃ c : ℝ, c < 1 ∧ ∀ y, 0 < y →
    IntegrableOn (fun x => x ^ α * b x y) (Ioo 0 y) ∧
      (∫ x in Ioo 0 y, x ^ α * b x y) / y ^ α ≤ c
  /-- The kernel bound in `X_{0,α}`: `n_{1,α}(y)/(1+y)^α` is bounded. -/
  b_weight : ∃ C : ℝ, ∀ y, 0 < y →
    IntegrableOn (fun x => (1 + x) ^ α * b x y) (Ioo 0 y) ∧
      (∫ x in Ioo 0 y, (1 + x) ^ α * b x y) / (1 + y) ^ α ≤ C

/-- The growth-fragmentation operator
`u ↦ -(r u)' - a u + ∫_x^∞ a(y) b(x,y) u(y) dy`. -/
noncomputable def growthFragOp (r a : ℝ → ℝ) (b : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv (fun z => r z * u z) x - a x * u x + ∫ y in Ioi x, a y * b x y * u y

/-- `V` is a positive `C_0`-semigroup on `X_{0,α}` that governs the growth-fragmentation equation
with coefficients `r, a, b`. -/
structure IsGrowthFragSemigroup (α : ℝ) (r a : ℝ → ℝ) (b : ℝ → ℝ → ℝ)
    (V : ℝ → X α →L[ℝ] X α) : Prop where
  /-- `V 0` is the identity. -/
  zero : V 0 = ContinuousLinearMap.id ℝ (X α)
  /-- The semigroup law. -/
  add : ∀ s t, 0 ≤ s → 0 ≤ t → V (s + t) = (V s).comp (V t)
  /-- Strong continuity: every orbit is continuous on `[0,∞)`. -/
  cont : ∀ f : X α, ContinuousOn (fun t => V t f) (Ici 0)
  /-- Positivity. -/
  pos : ∀ t, 0 ≤ t → ∀ f : X α, 0 ≤ f → 0 ≤ V t f
  /-- The generator of `V` extends the growth-fragmentation operator defined on the functions `u`
  with compact support in `(0,∞)` such that `r u` is continuously differentiable. Here `U` and `W`
  are the elements of `X_{0,α}` represented by `u` and by its image. -/
  generator : ∀ u : ℝ → ℝ, ContDiff ℝ 1 (fun x => r x * u x) → HasCompactSupport u →
    tsupport u ⊆ Ioi 0 → ∀ U W : X α, U =ᵐ[momentMeasure α] u →
      W =ᵐ[momentMeasure α] growthFragOp r a b u →
        Tendsto (fun t : ℝ => t⁻¹ • (V t U - U)) (𝓝[>] 0) (𝓝 W)

/-- There are coefficients that satisfy, for every `α > 1`, all the hypotheses under which the paper
proves a spectral gap in `X_α`, and for which no positive `C_0`-semigroup on `X_{0,α}` governs the
growth-fragmentation equation; in particular there is no spectral gap in `X_{0,α}`. -/
theorem main : ∃ (r a : ℝ → ℝ) (b : ℝ → ℝ → ℝ), ∀ α : ℝ, 1 < α →
    Hypotheses α r a b ∧
      ¬ ∃ V : ℝ → X α →L[ℝ] X α, IsGrowthFragSemigroup α r a b V := by sorry

end OMA.S_arxiv_2201_04832_c2
