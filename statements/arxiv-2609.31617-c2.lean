-- corrects: arxiv-2609.31617
import Mathlib

/-!
Singularity models for the Bernoulli free boundary problem from isoparametric hypersurfaces: in
every dimension n ≥ 5 an O(2) × O(n-2)-invariant one-phase cone has strictly lower density than the
axisymmetric De Silva-Jerison cone, https://arxiv.org/abs/2609.31617
Credit: @Harry-Jing

What the source asks. Benjy Firester, Raphael Tsiamis and Zihui Zhao ask which non-flat homogeneous
solution of the one-phase (Bernoulli) free boundary problem in `ℝⁿ` has the smallest density, and
conjecture that for `n ≥ 5` the smallest density is attained by an `O(k) × O(n-k)`-invariant cone.

What this edition states: a PARTIAL answer (the part that the source settles), not the conjecture.
For every `n ≥ 5` there are two non-flat homogeneous solutions `U`, `V` of the one-phase problem
in `ℝⁿ` such that `U` is `O(2) × O(n-2)`-invariant, `V` is the axisymmetric De Silva-Jerison
cone, and `Θ(U) < Θ(V)`. So the axisymmetric cone, the natural analogue of the Simons cone in this
problem, does not minimize the density in any dimension `n ≥ 5`, and it is beaten by a cone of the
symmetry type named in the conjecture.

Whose result: the source, Section 4 (the inequality `Θ_{2,1,n-3} < Θ̄_{1,n-2,n-2}` `in dimension 5
and above`, stated after Proposition 4.3; the cones are those of Theorem 1.1). `U` is the
Type I cone with parameters `(g, m₁, m₂) = (2, 1, n-3)`; `V` is the cone of
De Silva and Jerison.

NOT covered: the conjecture itself, that is, that an `O(k) × O(n-k)`-invariant cone has the lowest
density among ALL non-flat cones for `n ≥ 5`, the conjecture that the axisymmetric cone is the
minimizer for `n = 3, 4` (the source leaves both unproved), and the limits of the densities as `n → ∞`.

What the earlier statement got wrong: it stated only an auxiliary ODE lemma (Lemma 3.1 (i), the
strict log-concavity of a solution between two zeros); no cone and no density occurred in it.

Conventions. `ℝⁿ` is `EuclideanSpace ℝ (Fin n)`; the first `k` coordinates are those of index
`< k`. A homogeneous solution is a continuous nonnegative function `U`, not identically zero,
positively homogeneous of degree one, harmonic on `{U > 0}`, with `|∇U| = 1` on the free boundary.
The gradient condition is the classical one from the side of the positive phase: `|∇U(y)| → 1`
when `y → x` inside `{U > 0}`. It is required at every free boundary point other than the
vertex `0`, as in the source, where it is a condition on the sphere (the gradient of a non-flat
cone has no limit at the vertex). The density is the volume fraction
of the unit ball occupied by `{U > 0}`, as in the source. The De Silva-Jerison cone is
pinned down by its symmetry under `O(1) × O(n-1)` and by the shape of its positive phase, the
complement `{x₁² < z |x|²}` of a closed two-sided circular cone, with `0 < z < 1`; by Theorem 1.4
of the source it is the only non-flat axisymmetric solution, which is not restated here.
-/

namespace OMA.S_arxiv_2609_31617_c2

open MeasureTheory Filter Topology

/-- The squared length `x₁² + ... + x_k²` of the first `k` coordinates of `x ∈ ℝⁿ`. -/
noncomputable def headSq {n : ℕ} (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, if i.val < k then x i ^ 2 else 0

/-- `U` is a (nontrivial) homogeneous solution of degree one of the one-phase Bernoulli free
boundary problem in `ℝⁿ`: `ΔU = 0` in `{U > 0}`, `|∇U| = 1` on `∂{U > 0}` (away from the vertex,
as a limit from the positive phase), and `U(r x) = r U(x)` for `r ≥ 0`. -/
structure IsOnePhaseCone {n : ℕ} (U : EuclideanSpace ℝ (Fin n) → ℝ) : Prop where
  /-- `U` is continuous. -/
  continuous : Continuous U
  /-- `U` is nonnegative. -/
  nonneg : ∀ x, 0 ≤ U x
  /-- `U` is not identically zero. -/
  nontrivial : ∃ x, 0 < U x
  /-- `U` is positively homogeneous of degree one. -/
  homogeneous : ∀ r : ℝ, 0 ≤ r → ∀ x, U (r • x) = r * U x
  /-- `U` is harmonic in its positive phase. -/
  harmonic : InnerProductSpace.HarmonicOnNhd U {x | 0 < U x}
  /-- `|∇U| = 1` on the free boundary, as a limit from the positive phase. -/
  gradient_eq_one : ∀ x ∈ frontier {x | 0 < U x}, x ≠ 0 →
    Tendsto (fun y => ‖gradient U y‖) (𝓝[{y | 0 < U y}] x) (𝓝 1)

/-- `U` is a flat (half-space) solution `x ↦ max(⟨a, x⟩, 0)`, `|a| = 1`. -/
def IsFlat {n : ℕ} (U : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ a : EuclideanSpace ℝ (Fin n), ‖a‖ = 1 ∧ ∀ x, U x = max (inner ℝ a x) 0

/-- `U` is invariant under `O(k) × O(n-k)`: under every linear isometry of `ℝⁿ` that preserves the
length of the component in the first `k` coordinates (hence also of the other component). -/
def IsBiorthogonallyInvariant {n : ℕ} (k : ℕ) (U : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ g : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
    (∀ x, headSq k (g x) = headSq k x) → ∀ x, U (g x) = U x

/-- `V` is the axisymmetric De Silva-Jerison cone: a homogeneous solution invariant under
`O(1) × O(n-1)` whose positive phase is `{x₁² < z |x|²}` for some `0 < z < 1`. -/
def IsDeSilvaJerisonCone {n : ℕ} (V : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsOnePhaseCone V ∧ IsBiorthogonallyInvariant 1 V ∧
    ∃ z : ℝ, 0 < z ∧ z < 1 ∧ ∀ x, 0 < V x ↔ headSq 1 x < z * ‖x‖ ^ 2

/-- The density `Θ(U) = |{U > 0} ∩ B₁| / |B₁|` of a homogeneous solution. -/
noncomputable def density {n : ℕ} (U : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  (volume ({x | 0 < U x} ∩ Metric.ball 0 1)).toReal /
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal

/-- In every dimension `n ≥ 5` there is a non-flat `O(2) × O(n-2)`-invariant one-phase cone whose
density is strictly smaller than the density of the (non-flat, axisymmetric) De Silva-Jerison
cone. -/
theorem main : ∀ n : ℕ, 5 ≤ n → ∃ U V : EuclideanSpace ℝ (Fin n) → ℝ,
    IsOnePhaseCone U ∧ ¬ IsFlat U ∧ IsBiorthogonallyInvariant 2 U ∧
    IsDeSilvaJerisonCone V ∧ ¬ IsFlat V ∧
    density U < density V := by sorry

end OMA.S_arxiv_2609_31617_c2
