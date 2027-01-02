-- corrects: arxiv-2403.04911
import Mathlib

/-!
Fractional stochastic Landau-Lifshitz Navier-Stokes equations in dimension d ≥ 3: Existence and
(non-)triviality (R. Jin, N. Perkowski), https://arxiv.org/abs/2403.04911
Credit: @Harry-Jing

What the source asks. For θ = 1 and d ≥ 3 the source considers the stationary solution `u^N` of
  ∂_t u = Δ u - λ N^(1 - d/2) ρ^N * P div((ρ^N * u) ⊗ (ρ^N * u)) + √2 (-Δ)^(1/2) P ξ,
where P is the Leray projection and the Fourier transform of `ρ^N` is the indicator function of the
ball of radius N. Its only conjecture (Conjecture 6.5, announced in the abstract) says that `u^N`
converges weakly to the stationary solution of the linear equation
  ∂_t u = ν_eff Δ u + √(2 ν_eff) (-Δ)^(1/2) P ξ,   ν_eff = √(1 + λ² ω_d / (4 π² (d - 2))),
with ω_d = d π^(d/2) / Γ(1 + d/2).

What this edition states: the question itself, with its true answer, which is negative. On the unit
torus, in every dimension d ≥ 3 and for every coupling λ > 0 with
λ² ω_d / (4 π² (d - 2)) < 4 d / (d - 1)², the stationary solutions `u^N` do NOT converge in law to the
stationary solution of the linear equation with the conjectured diffusivity `ν_eff`; not even the
finite-dimensional distributions of the Fourier modes converge.

Whose result. That the conjectured value of ν_eff is incorrect was shown, for d = 3, by Kotitsas,
Romito, Yang and Zhu, https://arxiv.org/abs/2512.04567 (the corollary to their Theorem 1.1, proved in
Section 5), who also prove that a limit exists and is linear, with another constant 1 + D; for d ≥ 3 they
cut off frequencies by the sup norm. Here the cutoff is the Euclidean ball of the conjecture, and the
refutation in all dimensions d ≥ 3, in the stated range of λ, follows the same variational upper bound
for the diffusivity.

What the earlier statement got wrong: it only said that the Leray projection at a nonzero wavevector
has rank d - 1, a linear algebra step inside a proof, not the conjecture.

What is NOT covered: the existence of the limit and the value of the true diffusivity (proved in
arXiv:2512.04567), larger λ, and the version of the conjecture on the whole space ℝ^d. The existence
of the stationary solutions is Theorem 3.4 of the source and is not re-proved here: the theorem is about
every family of stationary solutions in the sense of the structure `StationarySolution` below.

Conventions. A field on the torus (ℝ/ℤ)^d is given by its Fourier coefficients
`û(k, j) = ∫ u_j(x) e^(-2πi k·x) dx`, k ∈ ℤ^d, j ∈ {1..d}; a cylinder function is a complex polynomial in
finitely many of them. Solutions are encoded by the martingale problem for the generator
`L^N = L_1 + G^N` computed in Section 3 of the source, on cylinder functions, as in its definitions of
energy solutions. As in the original notion of stationary energy solution (Gonçalves-Jara,
Gubinelli-Jara) the time-reversed process is required to solve the same problem with the opposite sign
of the nonlinearity; for the stationary solution this is automatic, because the white noise is
invariant and `G^N` is antisymmetric in L² of the white noise (Theorem 3.5 of the source). Times are
real numbers, and only times `t ≥ 0` matter.
-/

namespace OMA.S_arxiv_2403_04911_c2

open MeasureTheory ProbabilityTheory Filter
open scoped Topology BoundedContinuousFunction

/-- Index of a Fourier coefficient of a vector field on the torus: a wavevector in `ℤ^d` and a
component in `{1, ..., d}`. -/
abbrev Mode (d : ℕ) := (Fin d → ℤ) × Fin d

/-- The squared Euclidean norm `|k|²` of a wavevector. -/
noncomputable def normSq {d : ℕ} (k : Fin d → ℤ) : ℝ := ∑ i, (k i : ℝ) ^ 2

/-- The eigenvalue `(2π|k|)²` of `-Δ` on the mode `e^(2πi k·x)`. -/
noncomputable def eig {d : ℕ} (k : Fin d → ℤ) : ℝ := 4 * Real.pi ^ 2 * normSq k

/-- The Leray multiplier `δ_ij - k_i k_j / |k|²` (equal to `δ_ij` at `k = 0`). -/
noncomputable def leray {d : ℕ} (k : Fin d → ℤ) (i j : Fin d) : ℝ :=
  (if i = j then 1 else 0) - (k i : ℝ) * (k j : ℝ) / normSq k

/-- The covariance `E[û(v) û(w)]` of the mean-free, divergence-free white noise. -/
noncomputable def noiseCov {d : ℕ} (v w : Mode d) : ℝ :=
  if v.1 ≠ 0 ∧ w.1 = -v.1 then leray v.1 v.2 w.2 else 0

/-- The wavevectors `p ∈ ℤ^d` with `|p| ≤ N`: the support of the Fourier transform of `ρ^N`. -/
noncomputable def ball (d N : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) N).filter fun p => ∑ i, p i ^ 2 ≤ (N : ℤ) ^ 2

/-- The Fourier coefficient at `v = (k, j)` of `ρ^N * P div((ρ^N * u) ⊗ (ρ^N * u))`, as a polynomial in
the Fourier coefficients of `u`:
`2πi 1_{|k| ≤ N} ∑_{p + q = k, |p|, |q| ≤ N} ∑_{l, m} P_{jl}(k) k_m û_m(p) û_l(q)`. -/
noncomputable def nonlin {d : ℕ} (N : ℕ) (v : Mode d) : MvPolynomial (Mode d) ℂ :=
  if v.1 ∈ ball d N then
    ∑ p ∈ (ball d N).filter (fun p => v.1 - p ∈ ball d N), ∑ l, ∑ m,
      MvPolynomial.C (2 * Real.pi * Complex.I * (leray v.1 v.2 l : ℂ) * ((v.1 m : ℤ) : ℂ)) *
        (MvPolynomial.X (p, m) * MvPolynomial.X (v.1 - p, l))
  else 0

/-- The generator `L_1` of the linear equation `∂_t u = Δ u + √2 (-Δ)^(1/2) P ξ` on cylinder functions:
drift `-(2π|k|)² û(k)` and second-order part given by the covariance of the noise. -/
noncomputable def heatGen {d : ℕ} (F : MvPolynomial (Mode d) ℂ) : MvPolynomial (Mode d) ℂ :=
  MvPolynomial.mkDerivation ℂ
      (fun v : Mode d => (-(eig v.1 : ℂ)) • (MvPolynomial.X v : MvPolynomial (Mode d) ℂ)) F +
    ∑ v ∈ F.vars, ∑ w ∈ F.vars, ((eig v.1 * noiseCov v w : ℝ) : ℂ) •
      MvPolynomial.pderiv v (MvPolynomial.pderiv w F)

/-- The generator on cylinder functions of
`∂_t u = ν Δ u - c ρ^N * P div((ρ^N * u) ⊗ (ρ^N * u)) + √(2ν) (-Δ)^(1/2) P ξ`. -/
noncomputable def gen {d : ℕ} (ν c : ℝ) (N : ℕ) (F : MvPolynomial (Mode d) ℂ) :
    MvPolynomial (Mode d) ℂ :=
  (ν : ℂ) • heatGen F - (c : ℂ) • MvPolynomial.mkDerivation ℂ (nonlin N) F

/-- Stationary (energy) solution of
`∂_t u = ν Δ u - c ρ^N * P div((ρ^N * u) ⊗ (ρ^N * u)) + √(2ν) (-Δ)^(1/2) P ξ` on the unit torus, started from
the mean-free, divergence-free white noise; `u t ω (k, j)` is the Fourier coefficient at time `t`. -/
structure StationarySolution {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (ν c : ℝ) (N : ℕ)
    (P : Measure Ω) (u : ℝ → Ω → Mode d → ℂ) : Prop where
  /-- The underlying measure is a probability measure. -/
  prob : IsProbabilityMeasure P
  /-- Every `u t` is a random field. -/
  meas : ∀ t, Measurable (u t)
  /-- The paths are continuous, mode by mode. -/
  cont : ∀ ω v, Continuous fun t => u t ω v
  /-- The field is real-valued. -/
  real : ∀ t ω k j, u t ω (-k, j) = (starRingEnd ℂ) (u t ω (k, j))
  /-- The field is mean-free. -/
  meanFree : ∀ t ω j, u t ω (0, j) = 0
  /-- At every time the law is the divergence-free white noise: tested against a real trigonometric
  polynomial with coefficients `c`, it is a centred Gaussian variable of variance `‖P c‖²`. -/
  whiteNoise : ∀ t, 0 ≤ t → ∀ c : Mode d →₀ ℂ,
    (∀ k j, c (-k, j) = (starRingEnd ℂ) (c (k, j))) →
      P.map (fun ω => (c.sum fun v z => z * u t ω v).re) =
        gaussianReal 0 (Real.toNNReal
          (c.sum fun v z => ∑ j, noiseCov v (-v.1, j) * (z * (starRingEnd ℂ) (c (v.1, j))).re))
  /-- The process is stationary in time. -/
  stationary : ∀ (n : ℕ) (τ : Fin n → ℝ) (h : ℝ), (∀ i, 0 ≤ τ i) → 0 ≤ h →
    P.map (fun ω i => u (τ i + h) ω) = P.map (fun ω i => u (τ i) ω)
  /-- Martingale problem: `F(u_t) - F(u_s) - ∫_s^t (L F)(u_r) dr` has zero conditional expectation given
  the past up to time `s`. -/
  forward : ∀ (F : MvPolynomial (Mode d) ℂ) (s t : ℝ), 0 ≤ s → s ≤ t →
    P[fun ω => MvPolynomial.eval (u t ω) F - MvPolynomial.eval (u s ω) F -
        ∫ r in s..t, MvPolynomial.eval (u r ω) (gen ν c N F) |
      ⨆ r ∈ Set.Icc 0 s, MeasurableSpace.comap (u r) inferInstance] =ᵐ[P] 0
  /-- Martingale problem of the time-reversed process, for the opposite sign of the nonlinearity. -/
  backward : ∀ (F : MvPolynomial (Mode d) ℂ) (s t : ℝ), 0 ≤ s → s ≤ t →
    P[fun ω => MvPolynomial.eval (u s ω) F - MvPolynomial.eval (u t ω) F -
        ∫ r in s..t, MvPolynomial.eval (u r ω) (gen ν (-c) N F) |
      ⨆ r ∈ Set.Ici t, MeasurableSpace.comap (u r) inferInstance] =ᵐ[P] 0

/-- Convergence in law of the finite-dimensional distributions (finitely many times and Fourier modes);
it is implied by weak convergence in `C(ℝ₊, S'(𝕋^d))`. -/
def ConvergesInLaw {d : ℕ} {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
    (u : ∀ N, ℝ → Ω N → Mode d → ℂ) {Ω' : Type*} [MeasurableSpace Ω'] (Q : Measure Ω')
    (v : ℝ → Ω' → Mode d → ℂ) : Prop :=
  ∀ (n : ℕ) (τ : Fin n → ℝ) (m : Fin n → Mode d), (∀ i, 0 ≤ τ i) →
    ∀ g : (Fin n → ℂ) →ᵇ ℝ,
      Tendsto (fun N => ∫ ω, g (fun i => u N (τ i) ω (m i)) ∂(P N)) atTop
        (𝓝 (∫ ω, g (fun i => v (τ i) ω (m i)) ∂Q))

/-- The constant `ω_d = d π^(d/2) / Γ(1 + d/2)` of the conjecture. -/
noncomputable def omegaD (d : ℕ) : ℝ :=
  d * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma (1 + (d : ℝ) / 2)

/-- The effective diffusivity `ν_eff = √(1 + λ² ω_d / (4π² (d - 2)))` of Conjecture 6.5. -/
noncomputable def nuEff (d : ℕ) (lam : ℝ) : ℝ :=
  Real.sqrt (1 + lam ^ 2 * omegaD d / (4 * Real.pi ^ 2 * ((d : ℝ) - 2)))

/-- Conjecture 6.5 of the source fails on the torus, in every dimension `d ≥ 3`, for all couplings
`λ > 0` with `λ² ω_d / (4π² (d - 2)) < 4d / (d - 1)²`. -/
theorem main : ∀ (d : ℕ), 3 ≤ d → ∀ lam : ℝ, 0 < lam →
    lam ^ 2 * omegaD d / (4 * Real.pi ^ 2 * ((d : ℝ) - 2)) < 4 * d / ((d : ℝ) - 1) ^ 2 →
    ∀ (Ω : ℕ → Type) (_ : ∀ N, MeasurableSpace (Ω N)) (P : ∀ N, Measure (Ω N))
      (u : ∀ N, ℝ → Ω N → Mode d → ℂ) (Ω' : Type) (_ : MeasurableSpace Ω') (Q : Measure Ω')
      (v : ℝ → Ω' → Mode d → ℂ),
      (∀ N : ℕ, 1 ≤ N →
        StationarySolution 1 (lam * (N : ℝ) ^ (1 - (d : ℝ) / 2)) N (P N) (u N)) →
      StationarySolution (nuEff d lam) 0 0 Q v →
      ¬ ConvergesInLaw P u Q v := by sorry

end OMA.S_arxiv_2403_04911_c2
