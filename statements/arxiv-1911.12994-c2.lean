-- corrects: arxiv-1911.12994
import Mathlib

/-!
An obstruction to small-time controllability of the bilinear Schrödinger equation,
Ivan Beschastnyi, Ugo Boscain, Mario Sigalotti, https://arxiv.org/abs/1911.12994
Credit: @Harry-Jing

What the source asks. For the controlled Schrödinger equation
`i ∂ψ/∂t = -Δψ/2 + V ψ + u(t) W ψ` on a connected complete Riemannian manifold `M`, and the
controlled classical system with Hamiltonian `|p|²/2 + V(x) + u(t) W(x)` on `T*M`, the paper defines
the controllability diameters `T_q` (quantum) and `T_c` (classical), and conjectures
(Conjecture 1) that `T_c > 0` implies `T_q > 0`: if the classical system is not small-time
controllable, then the quantum system is not small-time controllable either.

What this edition states: a PARTIAL ANSWER, the case of the conjecture that the paper itself
settles, Theorems 1.2 and 1.3, in the flat situation `M = ℝ^m × ℝ^n` with the product metric, which
the paper singles out after these theorems. Let `V`, `W` be smooth with `-Δ/2 + V + uW` essentially
self-adjoint for every real `u` (Assumption 1 of the paper). Suppose that there is a nonempty open
set `Ω` in `ℝ^m` such that `W(·, y)` is constant on `Ω` for every `y`, and a Lipschitz function `c`
on `Ω` with `|d₁V(x, y)| ≤ c(x)` for all `x` in `Ω` and all `y`. Then `T_c > 0` and `T_q > 0`, so
neither system is small-time controllable and the conjecture holds for all these systems. The case
`n = 0` is the paper's case where the second factor is a point: `W` is constant on a nonempty open
subset of `M = ℝ^m`.

Whose result: Beschastnyi, Boscain and Sigalotti, the paper above.

What is NOT covered: Conjecture 1 for other pairs `V`, `W`, which is open as far as we know, and
Theorems 1.2 and 1.3 on curved manifolds (Mathlib has no Laplace-Beltrami operator).

What the earlier statement got wrong: it stated only that the first zero time of a continuous
function equal to 1 at time 0 is positive and lower semicontinuous, which involves neither the
Schrödinger equation, nor the classical system, nor controllability.

Conventions. `m` is positive: if the first factor were a point, the two conditions would hold for
every `V`, `W` and the theorem would fail, so this is implicit in the paper. A point of phase space
is written (position, momentum). Controls are piecewise constant, as in the paper. Operators act
first on smooth compactly supported functions, and essential self-adjointness refers to this domain.
Solutions of the Schrödinger equation are weak solutions, tested against these functions; for a
constant control and an essentially self-adjoint Hamiltonian with closure `H` the weak solution with
initial state `ψ₀` is the usual one, `exp(-itH) ψ₀`. Diameters take values in `[0, ∞]`, with infimum
of the empty set equal to `∞`.
-/

namespace OMA.S_arxiv_1911_12994_c2

open MeasureTheory Set Complex
open scoped ContDiff NNReal ENNReal InnerProductSpace Laplacian Gradient

/-- The Euclidean space `ℝ^k`. -/
abbrev E (k : ℕ) : Type := EuclideanSpace ℝ (Fin k)

/-- The configuration space `M = ℝ^m × ℝ^n`; its points are written `(x, y)`. -/
abbrev M (m n : ℕ) : Type := E m × E n

/-- The Hilbert space `L²(M)` of complex square integrable functions for Lebesgue measure. -/
abbrev L2M (m n : ℕ) : Type := Lp ℂ 2 (volume : Measure (M m n))

/-- The Laplacian of `M = ℝ^m × ℝ^n` with the flat product metric, `Δ = Δ₁ + Δ₂`: the Laplacian in
the variable `x` plus the Laplacian in the variable `y`. -/
noncomputable def lap {m n : ℕ} (f : M m n → ℂ) (z : M m n) : ℂ :=
  (Δ (fun x : E m => f (x, z.2))) z.1 + (Δ (fun y : E n => f (z.1, y))) z.2

/-- The operator `-Δ/2 + U` with real potential `U`, as an operator on functions. -/
noncomputable def schrodingerOp {m n : ℕ} (U : M m n → ℝ) (f : M m n → ℂ) (z : M m n) : ℂ :=
  -(1 / 2) * lap f z + (U z : ℂ) * f z

/-- The graph in `L²(M) × L²(M)` of the operator `-Δ/2 + U` with domain the smooth compactly
supported functions: all pairs `(f, -Δf/2 + U f)` with `f` such a function. -/
def opGraph {m n : ℕ} (U : M m n → ℝ) : Set (L2M m n × L2M m n) :=
  {p | ∃ f : M m n → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    p.1 =ᵐ[volume] f ∧ p.2 =ᵐ[volume] schrodingerOp U f}

/-- The graph of the adjoint of the operator `-Δ/2 + U` with domain the smooth compactly supported
functions: the pairs `(ψ, η)` with `⟪(-Δ/2 + U) f, ψ⟫ = ⟪f, η⟫` for all such `f`. -/
def adjointGraph {m n : ℕ} (U : M m n → ℝ) : Set (L2M m n × L2M m n) :=
  {q | ∀ p ∈ opGraph U, ⟪p.2, q.1⟫_ℂ = ⟪p.1, q.2⟫_ℂ}

/-- The operator `-Δ/2 + U` is essentially self-adjoint on the smooth compactly supported functions:
its closure is equal to its adjoint (equality of graphs). -/
def EssentiallySelfAdjoint {m n : ℕ} (U : M m n → ℝ) : Prop :=
  closure (opGraph U) = adjointGraph U

/-- A control `u` is piecewise constant: outside a finite set `S` of switching times it is constant,
that is, constant on every open interval that contains no point of `S`. -/
def PiecewiseConstant (u : ℝ → ℝ) : Prop :=
  ∃ S : Finset ℝ, ∀ a b : ℝ, (∀ t ∈ Ioo a b, t ∉ S) → ∃ v : ℝ, ∀ t ∈ Ioo a b, u t = v

/-- `ψ` is a solution on `[0, s]` of the controlled Schrödinger equation
`i ∂ψ/∂t = -Δψ/2 + V ψ + u(t) W ψ`: it is a continuous curve in `L²(M)` and, except at finitely many
times (the switching times of the control), for every smooth compactly supported `f`,
`d/dt ⟪f, ψ(t)⟫ = -i ⟪(-Δ/2 + V + u(t) W) f, ψ(t)⟫`. -/
def IsQuantumSolution {m n : ℕ} (V W : M m n → ℝ) (u : ℝ → ℝ) (s : ℝ) (ψ : ℝ → L2M m n) : Prop :=
  ContinuousOn ψ (Icc 0 s) ∧ ∃ S : Finset ℝ, ∀ t ∈ Ioo 0 s, t ∉ S →
    ∀ p ∈ opGraph (fun z => V z + u t * W z),
      HasDerivAt (fun τ => ⟪p.1, ψ τ⟫_ℂ) (-I * ⟪p.2, ψ t⟫_ℂ) t

/-- The unit sphere `S(M)` of `L²(M)`, the set of quantum states. -/
def states (m n : ℕ) : Set (L2M m n) := Metric.sphere 0 1

/-- The quantum reachable set in time at most `T` from the state `ψ₀`. -/
def quantumReach {m n : ℕ} (V W : M m n → ℝ) (T : ℝ) (ψ₀ : L2M m n) : Set (L2M m n) :=
  {φ | φ ∈ states m n ∧ ∃ s : ℝ, 0 ≤ s ∧ s ≤ T ∧ ∃ u : ℝ → ℝ, PiecewiseConstant u ∧
    ∃ ψ : ℝ → L2M m n, IsQuantumSolution V W u s ψ ∧ ψ 0 = ψ₀ ∧ ψ s = φ}

/-- The quantum controllability diameter `T_q`: the supremum over the states `ψ₀` of the infimum of
the times `T ≥ 0` such that the reachable set in time at most `T` from `ψ₀` is dense in `S(M)`. -/
noncomputable def Tq {m n : ℕ} (V W : M m n → ℝ) : ℝ≥0∞ :=
  ⨆ ψ₀ ∈ states m n, sInf {τ : ℝ≥0∞ | ∃ T : ℝ≥0, τ = T ∧
    closure (quantumReach V W T ψ₀) = states m n}

/-- The gradient on `M = ℝ^m × ℝ^n` of a real function: gradient in `x`, gradient in `y`. -/
noncomputable def grad {m n : ℕ} (U : M m n → ℝ) (z : M m n) : M m n :=
  (∇ (fun x : E m => U (x, z.2)) z.1, ∇ (fun y : E n => U (z.1, y)) z.2)

/-- `l` is a solution on `[0, s]` of the controlled classical system with Hamiltonian
`|p|²/2 + V(z) + u(t) W(z)`. The value `l t = (z, p)` is the pair of the position and the momentum:
`l` is continuous and, except at finitely many times (the switching times of the control),
`z' = p` and `p' = -∇V(z) - u(t) ∇W(z)`. -/
def IsClassicalSolution {m n : ℕ} (V W : M m n → ℝ) (u : ℝ → ℝ) (s : ℝ)
    (l : ℝ → M m n × M m n) : Prop :=
  ContinuousOn l (Icc 0 s) ∧ ∃ S : Finset ℝ, ∀ t ∈ Ioo 0 s, t ∉ S →
    HasDerivAt l ((l t).2, -grad V (l t).1 - u t • grad W (l t).1) t

/-- The classical reachable set in time at most `T` from the point `l₀` of phase space `T*M`. -/
def classicalReach {m n : ℕ} (V W : M m n → ℝ) (T : ℝ) (l₀ : M m n × M m n) :
    Set (M m n × M m n) :=
  {μ | ∃ s : ℝ, 0 ≤ s ∧ s ≤ T ∧ ∃ u : ℝ → ℝ, PiecewiseConstant u ∧
    ∃ l : ℝ → M m n × M m n, IsClassicalSolution V W u s l ∧ l 0 = l₀ ∧ l s = μ}

/-- The classical controllability diameter `T_c`: the infimum of the times `T ≥ 0` for which there
is a dense set `Υ` of phase space such that, for every `l₀` in `Υ`, the reachable set in time at
most `T` from `l₀` is dense in phase space. -/
noncomputable def Tc {m n : ℕ} (V W : M m n → ℝ) : ℝ≥0∞ :=
  sInf {τ : ℝ≥0∞ | ∃ T : ℝ≥0, τ = T ∧ ∃ Υ : Set (M m n × M m n), Dense Υ ∧
    ∀ l₀ ∈ Υ, closure (classicalReach V W T l₀) = univ}

/-- Theorems 1.2 and 1.3 of the paper on `M = ℝ^m × ℝ^n`: if `W(·, y)` is constant on a nonempty
open set `Ω` for every `y`, and the differential of `V` in `x` is bounded on `Ω × ℝ^n` by a Lipschitz
function of `x`, then `T_c > 0` and `T_q > 0`. -/
theorem main : ∀ (m n : ℕ), 0 < m → ∀ V W : M m n → ℝ, ContDiff ℝ ∞ V → ContDiff ℝ ∞ W →
    (∀ u : ℝ, EssentiallySelfAdjoint (fun z => V z + u * W z)) →
    ∀ Ω : Set (E m), IsOpen Ω → Ω.Nonempty →
    (∀ y : E n, ∀ x ∈ Ω, ∀ x' ∈ Ω, W (x, y) = W (x', y)) →
    ∀ (c : E m → ℝ) (L : ℝ≥0), LipschitzOnWith L c Ω →
    (∀ x ∈ Ω, ∀ y : E n, ‖fderiv ℝ (fun x' : E m => V (x', y)) x‖ ≤ c x) →
    0 < Tc V W ∧ 0 < Tq V W := by sorry

end OMA.S_arxiv_1911_12994_c2
