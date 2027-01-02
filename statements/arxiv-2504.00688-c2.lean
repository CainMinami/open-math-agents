-- corrects: arxiv-2504.00688
import Mathlib

/-!
A simple, fully-discrete, unconditionally energy-stable method for the two-phase Navier-Stokes Cahn-Hilliard model
with arbitrary density ratios, https://arxiv.org/abs/2504.00688
Credit: @Harry-Jing

What the source asks. Aaron Brunk and Marco F. P. ten Eikelder name as an open problem, for fully discrete schemes of
the two-phase Navier-Stokes Cahn-Hilliard (NSCH) model, provable energy stability under phase-field modifications such
as positive extensions of the density, and they answer it with a concrete finite element scheme.

What this edition states. It is the main theorem of that paper (Section 3.2, the theorem called Structure-preserving
properties, about the problem called Fully-discrete method): EVERY solution of the fully discrete scheme conserves the
phase-field mass and the total density, and satisfies the discrete energy dissipation law
  E(phi^{n+1}, v^{n+1}) + tau * D(mu^{n+1} + alpha p^{n+1}, v^{n+1}) <= E(phi^n, v^n),
where the density inside the kinetic energy is positively extended. It also records what the word dissipation means in
the source and is not written out there: D >= 0, so that the energy never exceeds its initial value, with no
restriction on the time step, the mesh or the density ratio. This is the answer the source
itself gives to the problem it poses. The result and the argument are theirs.

What the earlier statement got wrong. It stated only the pointwise algebraic identity for the discrete inertial term
tested with the new velocity, one line inside the proof. It had no scheme, no energy, no dissipation law, and no
positive extension.

What is NOT covered. Existence of solutions of the nonlinear discrete system, error estimates and the numerical
experiments (the source proves nothing about the first two), and the remarks on other finite element spaces and on
variable time steps.

Conventions.
* The space dimension d is arbitrary (the source has d = 2, 3); `vert` is the vertical coordinate direction, so the
  height is y(x) = x_vert and its gradient is the unit vector j. All brackets are integrals over the open set `Omega`
  for Lebesgue measure.
* The mesh is a finite geometric simplicial complex whose d-dimensional simplices cover the closure of `Omega`. The
  spaces are those of the source: continuous on the closure and polynomial of degree at most 1 (phase field, chemical
  potential, mean-free pressure) or at most 2 (velocity) on every simplex. Such functions are differentiable off the
  null set of simplex boundaries, and gradients are the classical ones there.
* Both families of boundary conditions of the source are covered. For walls the source asks v = 0 on a part Gamma_1 of
  the boundary and v.n = 0 on the rest, hence v.n = 0 on the whole boundary. The condition v.n = 0 is written in the
  standard weak form of a vanishing normal trace: the integral of q div v + v . grad q over `Omega` is 0 for all
  smooth q; for these continuous piecewise polynomial fields this is v.n = 0 on the boundary faces, by Gauss.
  For periodic conditions `Omega` is a cube identified with the torus; there the height y is not a periodic function
  and the gravitational energy makes no sense, so gravity is switched off (as in the periodic experiments of the
  source).
* The source clips the density and the viscosity outside [-1, 1] and says that other positive extensions can be used.
  Here `rhoExt` and `etaExt` are arbitrary extensions of the affine laws from [-1, 1] to the real line which are
  nonnegative, measurable and bounded on bounded sets; clipping is an example, and so is the literal text of the
  source, which interchanges the two constants outside [-1, 1]. The scheme uses `rhoExt` in the inertial
  term, the unmodified affine density in the convection and gravity terms, and `etaExt` in the viscous stress.
* The quantities with a star are placeholders in the source, for any reasonable approximation in time. Here they are
  arbitrary elements of the discrete spaces, chosen freely in every step; this includes the old and the new iterate.
* Functions that are continuous and piecewise linear (or piecewise constant) in time are given by their nodal values:
  `phi n` is the value at t^n = n tau, and `mu (n+1)`, `p (n+1)` are the values on the interval from t^n to t^{n+1}.
-/

namespace OMA.S_arxiv_2504_00688_c2

open MeasureTheory Matrix

/-- Physical space of dimension `d`. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The gradient of a scalar function, as the vector of its partial derivatives. -/
noncomputable def grad {d : ℕ} (u : E d → ℝ) (x : E d) : Fin d → ℝ :=
  fun k => fderiv ℝ u x (EuclideanSpace.single k 1)

/-- The velocity gradient: the entry `(i, k)` is the partial derivative of the component `v i` in direction `k`. -/
noncomputable def gradv {d : ℕ} (v : E d → Fin d → ℝ) (x : E d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i k => grad (fun z => v z i) x k

/-- The divergence of a vector field. -/
noncomputable def div {d : ℕ} (v : E d → Fin d → ℝ) (x : E d) : ℝ := (gradv v x).trace

/-- The Frobenius product `A : B` of two matrices. -/
def frob {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) : ℝ := ∑ i, ∑ k, A i k * B i k

/-- The affine mixture law `c₁ (1 + s) / 2 + c₂ (1 - s) / 2`, used for the density and for the viscosity. -/
noncomputable def mix (c₁ c₂ s : ℝ) : ℝ := c₁ * ((1 + s) / 2) + c₂ * ((1 - s) / 2)

/-- `ext` is a positive extension of the mixture law from the physical range `[-1, 1]` to all real numbers. -/
structure IsPositiveExtension (c₁ c₂ : ℝ) (ext : ℝ → ℝ) : Prop where
  eq_mix : ∀ s ∈ Set.Icc (-1 : ℝ) 1, ext s = mix c₁ c₂ s
  nonneg : ∀ s, 0 ≤ ext s
  measurable : Measurable ext
  locally_bounded : ∀ R : ℝ, ∃ C : ℝ, ∀ s, |s| ≤ R → ext s ≤ C

/-- The data of the NSCH model: constituent densities and viscosities, the interface parameter `γ`, the gravitational
constant `g`, the vertical direction, the mobility tensor, the potential `f`, and the extended density and viscosity. -/
structure Model (d : ℕ) where
  ρ₁ : ℝ
  ρ₂ : ℝ
  η₁ : ℝ
  η₂ : ℝ
  γ : ℝ
  g : ℝ
  vert : Fin d
  M : ℝ → Matrix (Fin d) (Fin d) ℝ
  f : ℝ → ℝ
  rhoExt : ℝ → ℝ
  etaExt : ℝ → ℝ

/-- The standing assumptions of the source on the data. -/
structure Model.Admissible {d : ℕ} (P : Model d) : Prop where
  ρ₁_nonneg : 0 ≤ P.ρ₁
  ρ₂_nonneg : 0 ≤ P.ρ₂
  ρ_pos : 0 < P.ρ₁ + P.ρ₂
  η₁_nonneg : 0 ≤ P.η₁
  η₂_nonneg : 0 ≤ P.η₂
  γ_pos : 0 < P.γ
  M_continuous : Continuous P.M
  M_posSemidef : ∀ s, (P.M s).PosSemidef
  f_smooth : ContDiff ℝ 1 P.f
  rhoExt_ext : IsPositiveExtension P.ρ₁ P.ρ₂ P.rhoExt
  etaExt_ext : IsPositiveExtension P.η₁ P.η₂ P.etaExt

/-- The (unmodified, affine) density `ρ(s)`. -/
noncomputable def Model.ρ {d : ℕ} (P : Model d) (s : ℝ) : ℝ := mix P.ρ₁ P.ρ₂ s

/-- The constant `α = (ρ₂ - ρ₁) / (ρ₁ + ρ₂)`. -/
noncomputable def Model.α {d : ℕ} (P : Model d) : ℝ := (P.ρ₂ - P.ρ₁) / (P.ρ₁ + P.ρ₂)

/-- The vertical unit vector. -/
def Model.j {d : ℕ} (P : Model d) : Fin d → ℝ := Pi.single P.vert 1

/-- The Cauchy stress `η (2 D + lam (div v) I)` with `D` the symmetric part of the velocity gradient `A`, `lam = -2/d`
and the extended viscosity. -/
noncomputable def Model.stress {d : ℕ} (P : Model d) (s : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  P.etaExt s • ((2 : ℝ) • ((1 / 2 : ℝ) • (A + Aᵀ)) + ((-2 / (d : ℝ)) * A.trace) • (1 : Matrix (Fin d) (Fin d) ℝ))

/-- The discrete energy: interface energy, potential, kinetic energy with the positively extended density, and
gravitational energy. -/
noncomputable def Model.energy {d : ℕ} (P : Model d) (Ω : Set (E d)) (φ : E d → ℝ) (v : E d → Fin d → ℝ) : ℝ :=
  ∫ x in Ω, (P.γ / 2 * (grad φ x ⬝ᵥ grad φ x) + P.f (φ x) + P.rhoExt (φ x) / 2 * (v x ⬝ᵥ v x)
    + P.g * P.ρ (φ x) * x P.vert)

/-- The dissipation rate with coefficients evaluated at the phase field `s`. -/
noncomputable def Model.dissipation {d : ℕ} (P : Model d) (Ω : Set (E d)) (s ξ : E d → ℝ)
    (v : E d → Fin d → ℝ) : ℝ :=
  ∫ x in Ω, (grad ξ x ⬝ᵥ (P.M (s x) *ᵥ grad ξ x) + frob (P.stress (s x) (gradv v x)) (gradv v x))

/-- The time average of `f'` over the step from `t^n = n τ` to `t^{n+1} = (n + 1) τ` along the linear interpolation
between the old value `b` and the new value `a`. -/
noncomputable def timeAvg (f : ℝ → ℝ) (τ : ℝ) (n : ℕ) (a b : ℝ) : ℝ :=
  (1 / τ) * ∫ t in ((n : ℝ) * τ)..(((n : ℝ) + 1) * τ), deriv f ((a - b) / τ * (t - ((n : ℝ) + 1) * τ) + a)

/-- The skew-symmetric convection form `(1/2) ⟨(u·∇)v, w⟩ - (1/2) ⟨(u·∇)w, v⟩`. -/
noncomputable def cskw {d : ℕ} (Ω : Set (E d)) (u v w : E d → Fin d → ℝ) : ℝ :=
  1 / 2 * (∫ x in Ω, (gradv v x *ᵥ u x) ⬝ᵥ w x) - 1 / 2 * ∫ x in Ω, (gradv w x *ᵥ u x) ⬝ᵥ v x

/-- A geometrically conforming partition of `Ω` into simplices: a finite simplicial complex whose `d`-dimensional
simplices (those with `d + 1` vertices) cover the closure of `Ω`. -/
structure Mesh {d : ℕ} (Ω : Set (E d)) where
  complex : Geometry.SimplicialComplex ℝ (E d)
  finite : complex.faces.Finite
  cover : closure Ω = ⋃ s ∈ {s ∈ complex.faces | s.card = d + 1}, convexHull ℝ (s : Set (E d))

/-- Continuous functions on the closure of `Ω` which are polynomials of degree at most `k` on every simplex. -/
def IsPiecewisePoly {d : ℕ} {Ω : Set (E d)} (T : Mesh Ω) (k : ℕ) (u : E d → ℝ) : Prop :=
  ContinuousOn u (closure Ω) ∧ ∀ s ∈ T.complex.faces, s.card = d + 1 →
    ∃ q : MvPolynomial (Fin d) ℝ, q.totalDegree ≤ k ∧
      ∀ x ∈ convexHull ℝ (s : Set (E d)), u x = MvPolynomial.eval (fun i => x i) q

/-- The two sets of boundary conditions of the source: periodic conditions on a cube of side `L`, or walls with no slip
on the part `Γ₁` of the boundary and no penetration on all of it. -/
inductive BoundaryCondition (d : ℕ) where
  | periodic (L : ℝ) : BoundaryCondition d
  | walls (Γ₁ : Set (E d)) : BoundaryCondition d

/-- The boundary condition fits the domain (and gravity is absent in the periodic case). -/
def BoundaryCondition.Fits {d : ℕ} (P : Model d) (Ω : Set (E d)) : BoundaryCondition d → Prop
  | .periodic L => 0 < L ∧ Ω = {x | ∀ i, 0 < x i ∧ x i < L} ∧ P.g = 0
  | .walls Γ₁ => Γ₁ ⊆ frontier Ω

/-- A scalar function takes equal values at opposite points of the boundary of the cube of side `L`. -/
def IsPeriodic {d : ℕ} (Ω : Set (E d)) (L : ℝ) (u : E d → ℝ) : Prop :=
  ∀ i, ∀ x ∈ closure Ω, x i = 0 → u (x + EuclideanSpace.single i L) = u x

/-- The normal component of `v` vanishes on the boundary of `Ω` (vanishing normal trace). -/
def NormalTraceZero {d : ℕ} (Ω : Set (E d)) (v : E d → Fin d → ℝ) : Prop :=
  ∀ q : E d → ℝ, ContDiff ℝ (⊤ : ℕ∞) q → ∫ x in Ω, (q x * div v x + v x ⬝ᵥ grad q x) = 0

/-- The condition on scalar functions: periodicity in the periodic case, nothing for walls. -/
def BoundaryCondition.Scalar {d : ℕ} (Ω : Set (E d)) : BoundaryCondition d → (E d → ℝ) → Prop
  | .periodic L, u => IsPeriodic Ω L u
  | .walls _, _ => True

/-- The condition on velocities: periodicity of every component, or `v = 0` on `Γ₁` and `v · n = 0` on the boundary. -/
def BoundaryCondition.Velocity {d : ℕ} (Ω : Set (E d)) : BoundaryCondition d → (E d → Fin d → ℝ) → Prop
  | .periodic L, v => ∀ i, IsPeriodic Ω L (fun x => v x i)
  | .walls Γ₁, v => (∀ x ∈ Γ₁, v x = 0) ∧ NormalTraceZero Ω v

/-- The space `V_h`: continuous piecewise linear functions. -/
def Vh {d : ℕ} {Ω : Set (E d)} (T : Mesh Ω) (bc : BoundaryCondition d) : Set (E d → ℝ) :=
  {u | IsPiecewisePoly T 1 u ∧ bc.Scalar Ω u}

/-- The space `Q_h`: the functions of `V_h` with mean zero. -/
def Qh {d : ℕ} {Ω : Set (E d)} (T : Mesh Ω) (bc : BoundaryCondition d) : Set (E d → ℝ) :=
  {q | q ∈ Vh T bc ∧ ∫ x in Ω, q x = 0}

/-- The space `X_h`: continuous piecewise quadratic velocity fields with the boundary condition. -/
def Xh {d : ℕ} {Ω : Set (E d)} (T : Mesh Ω) (bc : BoundaryCondition d) : Set (E d → Fin d → ℝ) :=
  {v | (∀ i, IsPiecewisePoly T 2 (fun x => v x i)) ∧ bc.Velocity Ω v}

/-- The fully discrete method of the source with time step `τ` and `N` steps. The starred quantities of the step from
`n` to `n + 1` are `φs n` and `vs n`. -/
structure IsSolution {d : ℕ} (P : Model d) {Ω : Set (E d)} (T : Mesh Ω) (bc : BoundaryCondition d) (τ : ℝ) (N : ℕ)
    (φ : ℕ → E d → ℝ) (v : ℕ → E d → Fin d → ℝ) (μ p : ℕ → E d → ℝ)
    (φs : ℕ → E d → ℝ) (vs : ℕ → E d → Fin d → ℝ) : Prop where
  φ_mem : ∀ n ≤ N, φ n ∈ Vh T bc
  v_mem : ∀ n ≤ N, v n ∈ Xh T bc
  μ_mem : ∀ n < N, μ (n + 1) ∈ Vh T bc
  p_mem : ∀ n < N, p (n + 1) ∈ Qh T bc
  φs_mem : ∀ n < N, φs n ∈ Vh T bc
  vs_mem : ∀ n < N, vs n ∈ Xh T bc
  phase : ∀ n < N, ∀ ψ ∈ Vh T bc,
    (∫ x in Ω, (φ (n + 1) x - φ n x) / τ * ψ x)
      - (∫ x in Ω, (φs n x • v (n + 1) x) ⬝ᵥ grad ψ x)
      + (∫ x in Ω, (P.M (φs n x) *ᵥ grad (fun z => μ (n + 1) z + P.α * p (n + 1) z) x) ⬝ᵥ grad ψ x) = 0
  potential : ∀ n < N, ∀ χ ∈ Vh T bc,
    (∫ x in Ω, μ (n + 1) x * χ x)
      - P.γ * (∫ x in Ω, grad (φ (n + 1)) x ⬝ᵥ grad χ x)
      - (∫ x in Ω, timeAvg P.f τ n (φ (n + 1) x) (φ n x) * χ x) = 0
  momentum : ∀ n < N, ∀ w ∈ Xh T bc,
    (∫ x in Ω, (((P.rhoExt (φ (n + 1) x) - P.rhoExt (φ n x)) / τ) • ((1 / 2 : ℝ) • v (n + 1) x)
        + P.rhoExt (φ n x) • ((1 / τ) • (v (n + 1) x - v n x))) ⬝ᵥ w x)
      + cskw Ω (fun x => P.ρ (φs n x) • vs n x) (v (n + 1)) w
      + (∫ x in Ω, frob (P.stress (φs n x) (gradv (v (n + 1)) x)) (gradv w x))
      - (∫ x in Ω, p (n + 1) x * div w x)
      + (∫ x in Ω, (φs n x • grad (μ (n + 1)) x) ⬝ᵥ w x)
      + (∫ x in Ω, ((P.ρ (φs n x) * P.g) • P.j) ⬝ᵥ w x) = 0
  continuity : ∀ n < N, ∀ q ∈ Qh T bc,
    (∫ x in Ω, div (v (n + 1)) x * q x)
      + P.α * (∫ x in Ω, (P.M (φs n x) *ᵥ grad (fun z => μ (n + 1) z + P.α * p (n + 1) z) x) ⬝ᵥ grad q x) = 0

/-- Structure preservation of the fully discrete scheme: conservation of mass and of total density, the energy
dissipation law for the energy with positively extended density, and unconditional energy stability. -/
theorem main : ∀ {d : ℕ} (P : Model d) (_ : P.Admissible) (Ω : Set (E d)) (_ : IsOpen Ω) (T : Mesh Ω)
    (bc : BoundaryCondition d) (_ : bc.Fits P Ω) (τ : ℝ) (_ : 0 < τ) (N : ℕ)
    (φ : ℕ → E d → ℝ) (v : ℕ → E d → Fin d → ℝ) (μ p : ℕ → E d → ℝ)
    (φs : ℕ → E d → ℝ) (vs : ℕ → E d → Fin d → ℝ),
    IsSolution P T bc τ N φ v μ p φs vs →
    ∀ n < N,
      (∫ x in Ω, φ (n + 1) x) = (∫ x in Ω, φ 0 x) ∧
      (∫ x in Ω, P.ρ (φ (n + 1) x)) = (∫ x in Ω, P.ρ (φ 0 x)) ∧
      P.energy Ω (φ (n + 1)) (v (n + 1))
          + τ * P.dissipation Ω (φs n) (fun z => μ (n + 1) z + P.α * p (n + 1) z) (v (n + 1))
        ≤ P.energy Ω (φ n) (v n) ∧
      0 ≤ P.dissipation Ω (φs n) (fun z => μ (n + 1) z + P.α * p (n + 1) z) (v (n + 1)) ∧
      P.energy Ω (φ (n + 1)) (v (n + 1)) ≤ P.energy Ω (φ 0) (v 0) := by sorry

end OMA.S_arxiv_2504_00688_c2
