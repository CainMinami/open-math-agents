-- corrects: arxiv-2311.17052
import Mathlib

/-!
Traveling waves of the mean-field limit for general jump sizes: they exist exactly for speeds at least v_**,
https://arxiv.org/abs/2311.17052
Credit: @Harry-Jing

The source (Y. Baryshnikov, A. L. Stolyar, A large-scale particle system with independent jumps and
distributed synchronization) proves for exponentially distributed jumps, J(x) = 1 - exp(-x), that the
mean-field model has a traveling wave of speed v if and only if v is at least the critical speed v_**
(Theorem on traveling wave shapes, part (i)), and it conjectures (Section Conjectures, part (i)):
`Suppose the jump size distribution J is such that alpha > 0. Then the unique TWS exists for any speed
v >= v_**, and does not exist for speeds v < v_**.`

What this edition states: the existence and nonexistence assertions of part (i) of that conjecture, for EVERY
jump size distribution on (0, infinity) and every rate lambda > 0 of independent jumps. A traveling wave shape
of speed v > 0 exists if and only if v_** <= v. The exponential case, which is the theorem proved in the paper,
is the instance J(x) = 1 - exp(-x), where v_** = (1 + sqrt lambda)^2.

This is a PARTIAL answer to the conjecture. NOT covered: the uniqueness (up to a shift) of the traveling wave
shape of a given speed, the bounds on the average speed of a mean-field limit in terms of the tail of its
initial state (parts (ii) and (iii)), and the convergence of the stationary distributions (part (iv)).

Whose result: the exponential case is the theorem of Baryshnikov and Stolyar. For general jumps the wave equation is
a nonlocal monostable equation with a one-sided jump kernel. That such equations have waves exactly for the
speeds above some threshold, and none when no exponential moment is finite, is due to H. Yagisita (Existence and
nonexistence of traveling waves for a nonlocal monostable equation, Publ. RIMS 45 (2009),
https://doi.org/10.2977/prims/1260476648). Here the threshold is identified with the explicit v_** of the source, and
the proof sent with this edition is self-contained.

What the earlier statement got wrong: it only computed the minimum of the explicit function
lambda/(1 - zeta) + 1/zeta for exponential jumps and mentioned neither traveling waves nor general jump sizes.

Conventions. As in the paper the synchronization rate is mu = 1. The jump law is a probability measure `ν` on the
reals with `ν (-∞, 0] = 0`, and J is its distribution function `cdf ν`. The paper normalizes the mean jump to 1;
this is not needed for the statement and therefore not assumed. The class of distribution functions (right-continuous,
nondecreasing, limits 0 and 1) is rendered by `StieltjesFunction ℝ` together with `IsDistribution`. A mean-field
model is the paper's definition, clause by clause; time is a real `t` and only `t ≥ 0` is constrained, and the
evolution equation is required at times `t > 0` at which the time derivative exists. The Stieltjes
integral of the paper is the integral against `(f t).measure`. The speed function v(zeta) takes the value `⊤`
(plus infinity) when the Laplace transform is infinite at -zeta, and v_** is its infimum over zeta > 0 in the extended reals.
So v_** is a real number exactly when alpha > 0, and v_** = ⊤ when alpha = 0, which is the convention of
the paper; in that case the theorem says that there is no traveling wave at all.
-/

namespace OMA.S_arxiv_2311_17052_c2

open MeasureTheory Filter Topology

/-- The class of proper probability distribution functions on the line: a right-continuous nondecreasing function
(a `StieltjesFunction`) with limit `0` at `-∞` and limit `1` at `+∞`. -/
structure IsDistribution (g : StieltjesFunction ℝ) : Prop where
  atBot : Tendsto g atBot (𝓝 0)
  atTop : Tendsto g atTop (𝓝 1)

/-- `ν` is the law of a jump size `Z > 0`: a probability measure on the reals which gives no mass to `(-∞, 0]`. -/
structure IsJumpLaw (ν : Measure ℝ) : Prop where
  prob : IsProbabilityMeasure ν
  pos : ν (Set.Iic 0) = 0

/-- A mean-field model with independent jump rate `lam`, jump law `ν` (distribution function `J = cdf ν`) and
synchronization rate `1`; `f t x` is the fraction of particles in `(-∞, x]` at time `t ≥ 0`.
(a) each `f t` is a distribution function; (b) for each `x`, `f t x` is nonincreasing and `(lam + 1)`-Lipschitz in `t`;
(c) wherever the time derivative exists,
`∂/∂t f_x(t) = -lam ∫_{(-∞, x]} (1 - J(x - y)) d_y f_y(t) - f_x(t) (1 - f_x(t))`. -/
structure IsMFM (lam : ℝ) (ν : Measure ℝ) (f : ℝ → StieltjesFunction ℝ) : Prop where
  distribution : ∀ t : ℝ, 0 ≤ t → IsDistribution (f t)
  nonincreasing : ∀ x : ℝ, AntitoneOn (fun t : ℝ => f t x) (Set.Ici 0)
  lipschitz : ∀ x s t : ℝ, 0 ≤ s → 0 ≤ t → |f t x - f s x| ≤ (lam + 1) * |t - s|
  evolution : ∀ x t : ℝ, 0 < t → DifferentiableAt ℝ (fun s : ℝ => f s x) t →
    deriv (fun s : ℝ => f s x) t =
      -lam * (∫ y in Set.Iic x, (1 - ProbabilityTheory.cdf ν (x - y)) ∂(f t).measure)
        - f t x * (1 - f t x)

/-- `φ` is a traveling wave shape of speed `v`: a distribution function such that `f_x(t) = φ(x - v t)` is a
mean-field model. -/
def IsTWS (lam : ℝ) (ν : Measure ℝ) (v : ℝ) (φ : StieltjesFunction ℝ) : Prop :=
  IsDistribution φ ∧
    ∃ f : ℝ → StieltjesFunction ℝ, IsMFM lam ν f ∧ ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, f t x = φ (x - v * t)

open Classical in
/-- The speed associated with the front tail exponent `ζ > 0`:
`v(ζ) = (1/ζ) (lam L(-ζ) - lam + 1)`, where `L(-ζ) = ∫ exp(ζ z) dJ(z)`; it is `+∞` when `L(-ζ) = +∞`. -/
noncomputable def speed (lam : ℝ) (ν : Measure ℝ) (ζ : ℝ) : EReal :=
  if Integrable (fun z : ℝ => Real.exp (ζ * z)) ν then
    (((1 / ζ) * (lam * (∫ z, Real.exp (ζ * z) ∂ν) - lam + 1) : ℝ) : EReal)
  else ⊤

/-- The critical speed `v_** = inf_{ζ > 0} v(ζ)` (minimum speed selection principle); it is `+∞` when
`L(-ζ) = +∞` for all `ζ > 0`. -/
noncomputable def criticalSpeed (lam : ℝ) (ν : Measure ℝ) : EReal :=
  ⨅ ζ : Set.Ioi (0 : ℝ), speed lam ν ζ

theorem main : ∀ lam : ℝ, 0 < lam → ∀ ν : Measure ℝ, IsJumpLaw ν → ∀ v : ℝ, 0 < v →
    ((∃ φ : StieltjesFunction ℝ, IsTWS lam ν v φ) ↔ criticalSpeed lam ν ≤ (v : EReal)) := by sorry

end OMA.S_arxiv_2311_17052_c2
