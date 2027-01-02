-- corrects: arxiv-2503.01537
import Mathlib

/-!
Which Schrödinger equation generates the quantum force of Monge-Ampère gravitating fluids?
https://arxiv.org/abs/2503.01537 (C. Léonard, R. Mohayaee, Monge-Ampère gravitating fluids. Least
action principles and particle systems, version 2: Section 11, subsection Which quantum force?, and
item (3.i) of Appendix A, What remains to be done)
Credit: @Harry-Jing

What the source asks. The paper needs a force `- grad^OW I(·|m)` on the Otto-Wasserstein manifold of
fluids (`I` is the Fisher information). Under the title What remains to be done it lists as a
challenging problem: (3.i) answer the questions on the nonlinear Schrödinger equation
`- iħ ∂_t Ψ - ħ² ΔΨ/2 + V(|Ψ|²) Ψ = 0`, where `V(x,q)` is a scalar potential depending on the measure
`q`; (3.ii) find a system of `N` interacting particles that produces the force as `N → ∞`.
The questions of (3.i) are:
  1. Is there a corresponding Newton equation `q̈ = - grad^OW_q U` satisfied by `q_t = |Ψ_t|² Leb`?
  2. In case this holds, what is the relation between `U(q)` and `V(q,·)`?
  3. What in particular if one takes `U(q) = I(q|Leb)`?
(The comment on version 2 says that the Schrödinger equation given for this force in version 1 is
false and that the problem is left open.)

What is stated: the complete answer to these three questions (problem (3.i) itself), for positive
densities. It is a PARTIAL answer to the programme of the paper: problem (3.ii), the microscopic
particle system mentioned at the end of the abstract, is NOT covered and remains open.
  First conjunct (questions 1 and 2). Let `Ψ` solve the equation with potential `V_t(q,·)`. Then
  `Ψ = √q e^{iθ/ħ}` with `q = |Ψ|²`, the velocity of `q` is `∇θ`, and `q` solves the Newton equation
  for the energy `U_t` if and only if `V_t(q_t,·)` is the first variation at `q_t` of
  `U_t - ħ² I(·|Leb)`. So the answer to 1 is yes as soon as `V(q,·)` is the first variation of some
  functional `W`, and the relation is `U = W + ħ² I(·|Leb)`, `δW/δq = V(q,·)`.
  Second conjunct (converse). Under this relation every regular solution of the Newton equation is
  the density of a solution of the nonlinear Schrödinger equation, up to a function `c(t)` of time
  alone added to `V` (only `∇V` acts on `q`; `c` changes `Ψ` by a phase that does not depend on `x`).
  Third conjunct (question 3). `U = I(·|Leb)` corresponds exactly to
  `V(q,·) = (1 - ħ²) Q(q|Leb) = - (1 - ħ²) Δ√q / (2√q)`, up to `c(t)`.
  Fourth conjunct (the force that the paper needs). `U_t = a(t) I(·|m_t)`, for any positive `m_t` of
  class `C³`, corresponds exactly to `V_t(q,·) = a(t) Q(q|m_t) - ħ² Q(q|Leb)`, up to `c(t)`. With
  `a(t) = 4 ε² e^{4t}` and `m_t = m^ε_t` the left side is the quantum force field of the paper.

Whose result. The computation is the Madelung transform (Madelung 1926); for a potential that does
not depend on `q` the Newton equation is the theorem of von Renesse quoted in the paper, and
nonlinear Schrödinger equations are treated as Newton equations on densities by Khesin, Misiołek and
Modin (https://arxiv.org/abs/1711.00321, https://arxiv.org/abs/1807.07172). Version 2 of the source
leaves the questions open. Version 1 (Section 9) wrote, with an informal argument, the potential of
the fourth conjunct for `a = c ħ²` (it equals `(c - 1) ħ² Q(q|m) - ħ² Q(m|Leb)`), but printed its
nonlinear term without the factor `Ψ`; the authors withdrew it. The equivalences stated here and the
proof are our own write-up of this calculation.

The earlier statement formalized only an elementary lemma of Section 8 on closest points in a finite
set, which the paper proves and which is none of its open problems.

Conventions. Measures are identified with their densities for Lebesgue measure on `ℝⁿ`. `J` is any
open time interval. The paper works formally (regularity is skipped there); here `Ψ`, `q`, `θ` are
`C³` on `J × ℝⁿ` and each `q_t` is a positive probability density with finite Fisher information.
Wave functions with zeros are not covered. The Otto-Wasserstein gradient is the gradient of the
first variation, and velocity, acceleration, `I(p|m)` and `Q(p|m)` are defined as in the paper.
-/

namespace OMA.S_arxiv_2503_01537_c2

open MeasureTheory Set
open scoped Gradient InnerProductSpace ContDiff Laplacian

/-- The configuration space `ℝⁿ` (the paper's state space of a `k`-fluid, `n = d k`). -/
abbrev Conf (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- The divergence `∇ · F` of a vector field on `ℝⁿ`. -/
noncomputable def divergence {n : ℕ} (F : Conf n → Conf n) (x : Conf n) : ℝ :=
  ∑ i, fderiv ℝ F x (EuclideanSpace.single i (1 : ℝ)) i

/-- The density of Lebesgue measure with respect to itself. -/
def leb {n : ℕ} : Conf n → ℝ := fun _ => 1

/-- The relative quantum potential `Q(p|m) = - (A^m √ρ) / √ρ`, where `ρ = p / m` and
`A^m = ∇ log √m · ∇ + Δ / 2` (Appendix on the quantum potential in the paper).
For `m = leb` it is `Q(p|Leb) = - Δ√p / (2 √p)`. -/
noncomputable def quantumPotential {n : ℕ} (p m : Conf n → ℝ) (x : Conf n) : ℝ :=
  -((inner ℝ (∇ (fun y => Real.log (√(m y))) x) (∇ (fun y => √(p y / m y)) x)
      + (Δ (fun y => √(p y / m y))) x / 2) / √(p x / m x))

/-- The Fisher information `I(p|m) = (1/2) ∫ |∇ √(p/m)|² dm` of `p` relative to `m`. -/
noncomputable def fisherInfo {n : ℕ} (p m : Conf n → ℝ) : ℝ :=
  (1 / 2) * ∫ x, ‖∇ (fun y => √(p y / m y)) x‖ ^ 2 * m x

/-- The integral that defines `I(p|m)` converges. -/
def FiniteFisher {n : ℕ} (p m : Conf n → ℝ) : Prop :=
  Integrable (fun x => ‖∇ (fun y => √(p y / m y)) x‖ ^ 2 * m x)

/-- The regular points of the Otto-Wasserstein manifold: positive probability densities of class
`C³` with finite Fisher information. -/
structure IsRegularDensity {n : ℕ} (p : Conf n → ℝ) : Prop where
  /-- three continuous derivatives (the force `∇ Q(p|Leb)` contains three derivatives of `p`) -/
  smooth : ContDiff ℝ 3 p
  /-- the density is positive everywhere -/
  pos : ∀ x, 0 < p x
  /-- total mass one -/
  mass : ∫ x, p x = 1
  /-- finite Fisher information -/
  finite : FiniteFisher p leb

/-- `φ` is a first variation of the functional `U` at the density `p`: for every smooth compactly
supported perturbation `h` of total mass zero, `(d/dτ) U(p + τ h) = ∫ φ h` at `τ = 0`. -/
def IsFirstVariation {n : ℕ} (U : (Conf n → ℝ) → ℝ) (p φ : Conf n → ℝ) : Prop :=
  ∀ h : Conf n → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h → ∫ x, h x = 0 →
    HasDerivAt (fun τ : ℝ => U (fun x => p x + τ * h x)) (∫ x, φ x * h x) 0

/-- `G` is the Otto-Wasserstein gradient of `U` at `p`: `G = ∇ φ` where `φ` is a first variation
of `U` at `p` (`φ` is unique up to an additive constant, so `G` is unique). -/
def IsOWGradient {n : ℕ} (U : (Conf n → ℝ) → ℝ) (p : Conf n → ℝ) (G : Conf n → Conf n) : Prop :=
  ∃ φ : Conf n → ℝ, ContDiff ℝ 1 φ ∧ IsFirstVariation U p φ ∧ ∀ x, G x = ∇ φ x

/-- The Otto-Wasserstein acceleration of a path whose velocity is `∇ θ_t`:
`(∂_t + ∇θ_t · ∇) ∇θ_t = ∇ (∂_t θ_t + |∇θ_t|² / 2)`. -/
noncomputable def acceleration {n : ℕ} (θ : ℝ → Conf n → ℝ) (t : ℝ) (x : Conf n) : Conf n :=
  ∇ (fun y => deriv (fun s => θ s y) t + ‖∇ (θ t) y‖ ^ 2 / 2) x

/-- The continuity equation `∂_t q + ∇ · (q ∇θ) = 0` at the times `t ∈ J`, which says that `∇ θ_t`
is the velocity of the path `q` in the Otto-Wasserstein manifold. -/
def ContinuityEq {n : ℕ} (J : Set ℝ) (q θ : ℝ → Conf n → ℝ) : Prop :=
  ∀ t ∈ J, ∀ x, deriv (fun s => q s x) t + divergence (fun y => q t y • ∇ (θ t) y) x = 0

/-- The Newton equation `acceleration of q = - grad^OW U_t (q_t)`, `t ∈ J`, for the path `q` whose
velocity is `∇ θ_t`, driven by the (possibly time dependent) energy functional `U_t`. -/
def NewtonEq {n : ℕ} (J : Set ℝ) (U : ℝ → (Conf n → ℝ) → ℝ) (q θ : ℝ → Conf n → ℝ) : Prop :=
  ContinuityEq J q θ ∧ ∀ t ∈ J, IsOWGradient (U t) (q t) (fun x => -acceleration θ t x)

/-- The Schrödinger equation `- i ħ ∂_t Ψ - ħ² ΔΨ / 2 + V_t Ψ = 0` at the times `t ∈ J`. -/
def SolvesSchrodinger {n : ℕ} (ħ : ℝ) (J : Set ℝ) (V : ℝ → Conf n → ℝ) (Ψ : ℝ → Conf n → ℂ) :
    Prop :=
  ∀ t ∈ J, ∀ x, -(Complex.I * (ħ : ℂ)) * deriv (fun s => Ψ s x) t
    - ((ħ : ℂ) ^ 2 / 2) * (Δ (Ψ t)) x + (V t x : ℂ) * Ψ t x = 0

/-- Born's formula: `q_t = |Ψ_t|²`. -/
noncomputable def born {n : ℕ} (Ψ : ℝ → Conf n → ℂ) : ℝ → Conf n → ℝ := fun t x => ‖Ψ t x‖ ^ 2

/-- The wave function `√q e^{i θ / ħ}` with density `q` and phase `θ / ħ`. -/
noncomputable def wave {n : ℕ} (ħ : ℝ) (q θ : ℝ → Conf n → ℝ) : ℝ → Conf n → ℂ :=
  fun t x => (√(q t x) : ℂ) * Complex.exp (Complex.I * ((θ t x / ħ : ℝ) : ℂ))

/-- `f` is of class `C³` jointly in time `t ∈ J` and space. -/
def C3On {n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (J : Set ℝ)
    (f : ℝ → Conf n → F) : Prop :=
  ContDiffOn ℝ 3 (fun z : ℝ × Conf n => f z.1 z.2) (J ×ˢ univ)

theorem main : ∀ (n : ℕ) (ħ : ℝ), 0 < ħ → ∀ J : Set ℝ, IsOpen J → J.OrdConnected →
    (∀ (V : ℝ → (Conf n → ℝ) → Conf n → ℝ) (Ψ : ℝ → Conf n → ℂ),
      C3On J Ψ → (∀ t ∈ J, IsRegularDensity (born Ψ t)) →
      (∀ t ∈ J, ContDiff ℝ 1 (V t (born Ψ t))) →
      SolvesSchrodinger ħ J (fun t => V t (born Ψ t)) Ψ →
      ∃ θ : ℝ → Conf n → ℝ, C3On J θ ∧ (∀ t ∈ J, ∀ x, Ψ t x = wave ħ (born Ψ) θ t x) ∧
        ContinuityEq J (born Ψ) θ ∧
        ∀ U : ℝ → (Conf n → ℝ) → ℝ, NewtonEq J U (born Ψ) θ ↔
          ∀ t ∈ J, IsFirstVariation (fun p => U t p - ħ ^ 2 * fisherInfo p leb) (born Ψ t)
            (V t (born Ψ t))) ∧
    (∀ (V : ℝ → (Conf n → ℝ) → Conf n → ℝ) (U : ℝ → (Conf n → ℝ) → ℝ) (q θ : ℝ → Conf n → ℝ),
      C3On J q → C3On J θ → (∀ t ∈ J, IsRegularDensity (q t)) →
      (∀ t ∈ J, ContDiff ℝ 1 (V t (q t))) →
      (∀ t ∈ J, IsFirstVariation (fun p => U t p - ħ ^ 2 * fisherInfo p leb) (q t) (V t (q t))) →
      NewtonEq J U q θ →
      ∃ c : ℝ → ℝ, SolvesSchrodinger ħ J (fun t x => V t (q t) x + c t) (wave ħ q θ)) ∧
    (∀ q θ : ℝ → Conf n → ℝ, C3On J q → C3On J θ → (∀ t ∈ J, IsRegularDensity (q t)) →
      (NewtonEq J (fun _ p => fisherInfo p leb) q θ ↔
        ∃ c : ℝ → ℝ, SolvesSchrodinger ħ J
          (fun t x => (1 - ħ ^ 2) * quantumPotential (q t) leb x + c t) (wave ħ q θ))) ∧
    (∀ (m : ℝ → Conf n → ℝ) (a : ℝ → ℝ) (q θ : ℝ → Conf n → ℝ),
      (∀ t ∈ J, ContDiff ℝ 3 (m t) ∧ ∀ x, 0 < m t x) →
      C3On J q → C3On J θ → (∀ t ∈ J, IsRegularDensity (q t) ∧ FiniteFisher (q t) (m t)) →
      (NewtonEq J (fun t p => a t * fisherInfo p (m t)) q θ ↔
        ∃ c : ℝ → ℝ, SolvesSchrodinger ħ J
          (fun t x => a t * quantumPotential (q t) (m t) x - ħ ^ 2 * quantumPotential (q t) leb x
            + c t) (wave ħ q θ))) := by sorry

end OMA.S_arxiv_2503_01537_c2
