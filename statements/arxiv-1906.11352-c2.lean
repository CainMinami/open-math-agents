-- corrects: arxiv-1906.11352
import Mathlib

/-!
# Stability of the spacetime positive mass theorem in spherical symmetry, all dimensions `n ≥ 3`

Stability of the Spacetime Positive Mass Theorem in Spherical Symmetry, https://arxiv.org/abs/1906.11352
Credit: @Harry-Jing

What the source asks. Bryden, Khuri and Sormani conjecture that the spacetime positive mass theorem
is stable: asymptotically flat initial data `(M_j, g_j, k_j)` with the dominant energy condition and
without interior horizons, whose masses tend to zero, embed isometrically as graphs `t = f_j(x)` in
static spacetimes `(ℝ × M_j, -dt² + ḡ_j)` which converge to Minkowski space, and the second
fundamental forms `h_j` of the graphs satisfy `h_j - k_j → 0` in `L^p`, `1 ≤ p < 2`, when the `k_j`
are bounded in `L²` (Conjecture 1.3). Their main theorem (Theorem 1.2) settles the spherically
symmetric case in every dimension `n ≥ 3`.

What this edition states. A partial answer to the conjecture: the spherically symmetric case, which
is the main theorem of the paper (Bryden, Khuri, Sormani, same link). For a sequence of spherically
symmetric data with masses tending to zero there are smooth graph functions `f_j` such that, with
`ḡ_j = g_j + df_j²`:
(1) the area radius is a coordinate, its value at the inner end tends to `0` (the consequence of the
    Penrose inequality recorded in the paper), and in that coordinate
    `ḡ_j = (1 + f_j'²) / ρ_j'² dρ² + ρ² g_S` converges to the Euclidean metric `dρ² + ρ² g_S`
    uniformly outside every ball around the centre;
(2) for all `R > 0`, `d > R` the `ḡ_j`-volume of `Ω_R ∩ T_d(Σ_R)` tends to the volume of the
    Euclidean ball of radius `R`;
(3) if the `L²(M_j, g_j)` norms of `k_j` are bounded, then for every `1 ≤ p < 2` the
    `L^p(Ω_R ∩ T_d(Σ_R), ḡ_j)` norm of `h_j - k_j` tends to zero.

What the earlier statement got wrong: it was only the explicit Jang solution on one Schwarzschild
slice, a worked example, and said nothing about sequences with small mass.

What is NOT covered. The conjecture without spherical symmetry is neither stated nor settled here.
The paper words the convergence of the base manifolds as volume preserving intrinsic flat convergence;
integral currents are not in Mathlib, so that distance is not formalized and its convergence is not
asserted: (1) and (2) are the convergence of the metrics away from the centre and of the total
volumes, the main inputs from which the paper deduces it (by a theorem of Lakzian and Sormani). The `f_j` are only claimed to exist, as in
Theorem 1.2; they are not claimed to solve the Jang equation (the paper constructs them that way).

Conventions. As in Section 3 of the paper the metric is written in the radial arclength `s ≥ 0`,
`g = ds² + ρ(s)² g_S`, and `k = k_n ds² + k_t ρ² g_S`, with `g_S` the round metric of the unit sphere
`S^{n-1}`; only the values for `s ≥ 0` matter. Of asymptotic flatness only the consequences listed in
`AsymptoticallyFlat` are assumed, for each member of the sequence separately (the paper assumes more,
uniformly in `j`), and only the symmetry spheres are required not to be horizons; so the
hypotheses are weaker than those of the paper. The ADM mass is the limit at infinity of the
Hawking mass `ρ^{n-2} (1 - ρ'²) / 2`, the expression used in Section 3.3 of the paper. The divergence
of `k` is the standard `k_n' + (n-1) (ρ'/ρ) (k_n - k_t)`; the paper's display in Section 3.4 has other
coefficients, a misprint. The neighbourhood `T_d` is taken for the distance of `ḡ_j`. Volumes and
`L^p` norms are integrals over the sphere bundle: the area of the unit sphere is `n` times the
volume of the unit ball. They take values in `[0, ∞]`, so no integrability is hidden.
-/

namespace OMA.S_arxiv_1906_11352_c2

open Filter Topology MeasureTheory Set
open scoped ENNReal ContDiff

/-- The radial functions of a spherically symmetric initial data set: `g = ds² + ρ(s)² g_S`,
`k = k_n ds² + k_t ρ(s)² g_S`, for `s ≥ 0` the distance to the centre or to the inner boundary. -/
structure InitialData where
  /-- the area radius `ρ` -/
  rho : ℝ → ℝ
  /-- the normal component of `k` -/
  kn : ℝ → ℝ
  /-- the tangential component of `k` -/
  kt : ℝ → ℝ
  rho_smooth : ContDiff ℝ ∞ rho
  kn_smooth : ContDiff ℝ ∞ kn
  kt_smooth : ContDiff ℝ ∞ kt
  rho_pos : ∀ s, 0 < s → 0 < rho s

/-- Scalar curvature of `ds² + ρ² g_S` in dimension `n`. -/
noncomputable def scal (n : ℕ) (D : InitialData) (s : ℝ) : ℝ :=
  ((n : ℝ) - 1) / D.rho s ^ 2 *
    (((n : ℝ) - 2) * (1 - deriv D.rho s ^ 2) - 2 * D.rho s * deriv (deriv D.rho) s)

/-- The trace of `k`. -/
noncomputable def trK (n : ℕ) (D : InitialData) (s : ℝ) : ℝ := D.kn s + ((n : ℝ) - 1) * D.kt s

/-- The squared norm of `k` with respect to `g`. -/
noncomputable def normSqK (n : ℕ) (D : InitialData) (s : ℝ) : ℝ :=
  D.kn s ^ 2 + ((n : ℝ) - 1) * D.kt s ^ 2

/-- Energy density: `16 π μ = R_g + (Tr k)² - |k|²`. -/
noncomputable def mu (n : ℕ) (D : InitialData) (s : ℝ) : ℝ :=
  (scal n D s + trK n D s ^ 2 - normSqK n D s) / (16 * Real.pi)

/-- The radial component of the divergence of `k`. -/
noncomputable def divK (n : ℕ) (D : InitialData) (s : ℝ) : ℝ :=
  deriv D.kn s + ((n : ℝ) - 1) * (deriv D.rho s / D.rho s) * (D.kn s - D.kt s)

/-- Momentum density (its only component, the radial one): `8 π J = div (k - (Tr k) g)`. -/
noncomputable def momentum (n : ℕ) (D : InitialData) (s : ℝ) : ℝ :=
  (divK n D s - deriv (trK n D) s) / (8 * Real.pi)

/-- The dominant energy condition `μ ≥ |J|`. -/
def DominantEnergy (n : ℕ) (D : InitialData) : Prop := ∀ s, 0 < s → |momentum n D s| ≤ mu n D s

/-- The future null expansion `θ₊ = H + Tr_S k` of the symmetry sphere at `s`. -/
noncomputable def thetaPlus (n : ℕ) (D : InitialData) (s : ℝ) : ℝ :=
  ((n : ℝ) - 1) * (deriv D.rho s / D.rho s + D.kt s)

/-- The past null expansion `θ₋ = H - Tr_S k` of the symmetry sphere at `s`. -/
noncomputable def thetaMinus (n : ℕ) (D : InitialData) (s : ℝ) : ℝ :=
  ((n : ℝ) - 1) * (deriv D.rho s / D.rho s - D.kt s)

/-- No symmetry sphere away from the inner end is an apparent horizon. -/
def NoInteriorHorizon (n : ℕ) (D : InitialData) : Prop :=
  ∀ s, 0 < s → thetaPlus n D s ≠ 0 ∧ thetaMinus n D s ≠ 0

/-- The inner end `s = 0` is either a regular centre (the manifold is `ℝⁿ`), or a boundary sphere
which is a future or past apparent horizon (the manifold is `ℝⁿ` minus a ball). -/
def InnerEnd (n : ℕ) (D : InitialData) : Prop :=
  (D.rho 0 = 0 ∧ deriv D.rho 0 = 1) ∨
    (0 < D.rho 0 ∧ (thetaPlus n D 0 = 0 ∨ thetaMinus n D 0 = 0))

/-- Consequences of asymptotic flatness: the area radius tends to infinity with slope tending to
`1`, and `k = O(ρ^{1-n})`. -/
def AsymptoticallyFlat (n : ℕ) (D : InitialData) : Prop :=
  Tendsto D.rho atTop atTop ∧ Tendsto (deriv D.rho) atTop (𝓝 1) ∧
    ∃ C : ℝ, ∀ᶠ s in atTop, |D.kn s| ≤ C / D.rho s ^ (n - 1) ∧ |D.kt s| ≤ C / D.rho s ^ (n - 1)

/-- `m` is the ADM mass: the limit at infinity of the Hawking mass `ρ^{n-2} (1 - ρ'²) / 2`. -/
def HasADMMass (n : ℕ) (D : InitialData) (m : ℝ) : Prop :=
  Tendsto (fun s => D.rho s ^ (n - 2) / 2 * (1 - deriv D.rho s ^ 2)) atTop (𝓝 m)

/-- The factor `√(1 + f'²)`: the metric `ḡ = g + df²` is `(1 + f'²) ds² + ρ² g_S`. -/
noncomputable def lapse (f : ℝ → ℝ) (s : ℝ) : ℝ := Real.sqrt (1 + deriv f s ^ 2)

/-- Normal component of the second fundamental form `h = ∇²f / √(1 + |∇f|²)` of the graph. -/
noncomputable def hn (f : ℝ → ℝ) (s : ℝ) : ℝ := deriv (deriv f) s / lapse f s

/-- Tangential component of the second fundamental form `h = ∇²f / √(1 + |∇f|²)` of the graph. -/
noncomputable def ht (D : InitialData) (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  deriv D.rho s / D.rho s * deriv f s / lapse f s

/-- The norm `|h - k|` with respect to `ḡ = (1 + f'²) ds² + ρ² g_S`. -/
noncomputable def diffNorm (n : ℕ) (D : InitialData) (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  Real.sqrt (((hn f s - D.kn s) / (1 + deriv f s ^ 2)) ^ 2 +
    ((n : ℝ) - 1) * (ht D f s - D.kt s) ^ 2)

/-- The area of the unit sphere `S^{n-1}`. -/
noncomputable def sphereArea (n : ℕ) : ℝ≥0∞ :=
  n * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)

/-- Volume, for `ḡ = g + df²`, of the spherically symmetric region with radial set `S`. -/
noncomputable def vol (n : ℕ) (D : InitialData) (f : ℝ → ℝ) (S : Set ℝ) : ℝ≥0∞ :=
  sphereArea n * ∫⁻ s in S, ENNReal.ofReal (D.rho s ^ (n - 1) * lapse f s)

/-- The `L^p` norm, for the volume of `ḡ = g + df²`, of the radial function `F` on the spherically
symmetric region with radial set `S` (for `f = 0` the volume is that of `g`). -/
noncomputable def radialLpNorm (n : ℕ) (D : InitialData) (f : ℝ → ℝ) (p : ℝ) (S : Set ℝ)
    (F : ℝ → ℝ) : ℝ≥0∞ :=
  (sphereArea n * ∫⁻ s in S,
    ENNReal.ofReal (|F s| ^ p * (D.rho s ^ (n - 1) * lapse f s))) ^ (1 / p)

/-- The radial set of `Ω_R ∩ T_d(Σ_R)`: points of area radius at most `R` whose `ḡ`-distance to the
symmetry sphere `Σ_R` of area radius `R` is less than `d`. -/
def region (D : InitialData) (f : ℝ → ℝ) (R d : ℝ) : Set ℝ :=
  {s | 0 < s ∧ D.rho s ≤ R ∧ ∃ t, 0 < t ∧ D.rho t = R ∧ |∫ u in s..t, lapse f u| < d}

/-- Stability of the spacetime positive mass theorem for spherically symmetric initial data. -/
theorem main : ∀ n : ℕ, 3 ≤ n → ∀ (D : ℕ → InitialData) (m : ℕ → ℝ),
    (∀ j, DominantEnergy n (D j)) → (∀ j, NoInteriorHorizon n (D j)) →
    (∀ j, InnerEnd n (D j)) → (∀ j, AsymptoticallyFlat n (D j)) →
    (∀ j, HasADMMass n (D j) (m j)) → Tendsto m atTop (𝓝 0) →
    ∃ f : ℕ → ℝ → ℝ,
      (∀ j, ContDiff ℝ ∞ (f j) ∧ ∀ᶠ s in 𝓝 0, deriv (f j) s = 0) ∧
      (∀ j s, 0 < s → 0 < deriv (D j).rho s) ∧
      Tendsto (fun j => (D j).rho 0) atTop (𝓝 0) ∧
      (∀ δ > 0, ∀ ε > 0, ∀ᶠ j in atTop, ∀ s, 0 < s → δ ≤ (D j).rho s →
        |(1 + deriv (f j) s ^ 2) / deriv (D j).rho s ^ 2 - 1| < ε) ∧
      (∀ R > 0, ∀ d > R, Tendsto (fun j => vol n (D j) (f j) (region (D j) (f j) R d)) atTop
        (𝓝 (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)))) ∧
      ((∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ j, radialLpNorm n (D j) (fun _ => 0) 2 (Ioi 0)
          (fun s => Real.sqrt (normSqK n (D j) s)) ≤ C) →
        ∀ p : ℝ, 1 ≤ p → p < 2 → ∀ R > 0, ∀ d > R,
          Tendsto (fun j => radialLpNorm n (D j) (f j) p (region (D j) (f j) R d)
            (diffNorm n (D j) (f j))) atTop (𝓝 0)) := by sorry

end OMA.S_arxiv_1906_11352_c2
