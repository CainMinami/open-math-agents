-- corrects: arxiv-2608.08902
import Mathlib

/-!
Modular resurgent structures for vectors: median resummation of the Eichler integrals of
unary theta series, https://arxiv.org/abs/2608.08902
Credit: @Harry-Jing

What the source asks. M. C. N. Cheng, I. Coman, V. Fantini and C. Rella conjecture that a vector
of q-series (with Mellin transforms that are linear combinations of L-functions) whose asymptotic
expansion as `τ → 0` in the upper half-plane is a vector-valued modular resurgent series is
(Conjecture on summability) reconstructed by the median resummation of that expansion, and
(Conjecture on modularity) a vector-valued holomorphic quantum modular form.

What this edition states. It is a PARTIAL ANSWER: the summability conjecture for the main family of
the paper, the vectors of Eichler integrals of the unary theta series of weight `1/2 + ν`,
`ν = 0, 1`, for every index `N ≥ 1` and every component `k` of the folded vector (`0 ≤ k ≤ N` for
`ν = 0`, `1 ≤ k ≤ N - 1` for `ν = 1`; the case `ν = 1` is that of the false theta functions of
quantum topology). This is a result of the same paper (the Proposition `For ν = 0, 1, the vector of
Eichler integrals is reconstructed via median resummation` in the section Verification of the
conjectures), https://arxiv.org/abs/2608.08902. In detail, for each component there are a formal
power series `c` and a function `B` such that: `c` is the asymptotic expansion, as `τ → 0` in the
upper half-plane, of the Eichler integral (minus the elementary term `i / (π τ)` if `ν = 0`, as in
the source); `B` is the analytic continuation of the Borel transform of `c` to the plane minus the
points `π i m² / (2 N)`, `m ≥ 1`, which all lie on the ray of angle `π / 2`; each of these points is
at most a simple pole, with the Stokes constant given in the source; and the average of the two
lateral Borel-Laplace sums on either side of that ray is exactly the Eichler integral (minus the
same elementary term).

What the earlier statement got wrong. It only expanded a divisor Dirichlet series in Dirichlet
characters (finite Fourier inversion, a lemma of the paper) and said nothing on median resummation
or quantum modularity.

NOT covered: the two conjectures for general vectors of q-series (open), the quantum modularity of
these Eichler integrals, the q-Pochhammer family of the paper, and the fact that the Dirichlet
series of the Stokes constants are linear combinations of Dirichlet L-functions.

Conventions. `q = exp (2 π i τ)`. As in the source, the series is multiplied by `τ ^ η`,
`η = 3/2 - ν`, before the Borel transform, and the result is divided by `τ ^ η`: the Borel transform
of `∑ c ℓ τ ^ (ℓ + η)` is `ξ ^ (η - 1) * B ξ` with `B ξ = ∑ c ℓ / Γ (ℓ + η) ξ ^ ℓ` near `0`. Powers
are principal. Asymptotic expansions are uniform on every sector `δ |τ| ≤ Im τ`, `δ > 0`. An
asymptotic expansion is unique, and so is the continuation `B` (the plane minus the poles is
connected), hence the existential quantifiers on `c` and `B` only name these objects.
-/

namespace OMA.S_arxiv_2608_08902_c2

open Filter Topology

/-- The Eichler integral of the unary theta series of index `N`, residue `k` and weight `1/2 + ν`:
the sum over `n ≡ k` mod `2 N` of `sgn n * n ^ (1 - ν) * q ^ (n ^ 2 / (4 N))`, `ν = 0, 1`. -/
noncomputable def EI (ν N k : ℕ) (τ : ℂ) : ℂ :=
  ∑' n : ℤ, if n ≡ (k : ℤ) [ZMOD (2 * N : ℤ)] then
    (n.sign : ℂ) * (n : ℂ) ^ (1 - ν) *
      Complex.exp (2 * Real.pi * Complex.I * τ * ((n : ℂ) ^ 2 / (4 * N))) else 0

/-- The Eichler integral without its elementary singular term at `τ = 0`, which is `i / (π τ)`
for `ν = 0` and is absent for `ν = 1`. -/
noncomputable def EIreg (ν N k : ℕ) (τ : ℂ) : ℂ :=
  EI ν N k τ - if ν = 0 then Complex.I / (Real.pi * τ) else 0

/-- `∑ c ℓ τ ^ ℓ` is the asymptotic expansion of `F` as `τ → 0` in the upper half-plane,
uniformly on each sector `δ * |τ| ≤ Im τ`. -/
def IsAsymptoticExpansion (F : ℂ → ℂ) (c : ℕ → ℂ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ L : ℕ,
    (fun τ => F τ - ∑ l ∈ Finset.range L, c l * τ ^ l)
      =O[𝓝 0 ⊓ 𝓟 {τ : ℂ | 0 < τ.im ∧ δ * ‖τ‖ ≤ τ.im}] (fun τ => τ ^ L)

/-- The tower of singularities in the Borel plane: the points `π i m ^ 2 / (2 N)`, `m ≥ 1`. -/
def poles (N : ℕ) : Set ℂ :=
  {ρ | ∃ m : ℕ, 1 ≤ m ∧ ρ = Real.pi * Complex.I * (m : ℂ) ^ 2 / (2 * N)}

/-- `ξ ^ (η - 1) * B ξ` is the Borel transform of `∑ c ℓ τ ^ (ℓ + η)`, continued analytically to
the complement of `P`: `B` is holomorphic off `P`, and near `0` it is the sum of the convergent
series `∑ c ℓ / Γ (ℓ + η) * ξ ^ ℓ`. -/
def IsBorelTransform (η : ℝ) (c : ℕ → ℂ) (P : Set ℂ) (B : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ B Pᶜ ∧
    ∀ᶠ ξ in 𝓝 (0 : ℂ), HasSum (fun l : ℕ => c l / Complex.Gamma (l + η) * ξ ^ l) (B ξ)

/-- The integrand of the Laplace integral of `ξ ^ (η - 1) * B ξ` along the ray of angle `θ`,
parametrised by `ξ = r * exp (i θ)`, `r > 0`. -/
noncomputable def laplaceIntegrand (η : ℝ) (B : ℂ → ℂ) (θ : ℝ) (τ : ℂ) (r : ℝ) : ℂ :=
  Complex.exp (θ * Complex.I) *
    (Complex.exp (-(r * Complex.exp (θ * Complex.I)) / τ) *
      ((r * Complex.exp (θ * Complex.I)) ^ ((η : ℂ) - 1) * B (r * Complex.exp (θ * Complex.I))))

/-- The Borel-Laplace sum at angle `θ` of `∑ c ℓ τ ^ ℓ`, where `B` is as in `IsBorelTransform`:
the Laplace integral along the ray of angle `θ`, divided by `τ ^ η`. -/
noncomputable def borelSum (η : ℝ) (B : ℂ → ℂ) (θ : ℝ) (τ : ℂ) : ℂ :=
  τ ^ (-(η : ℂ)) * ∫ r in Set.Ioi (0 : ℝ), laplaceIntegrand η B θ τ r

/-- The Stokes constant at the point `π i m ^ 2 / (2 N)` of the source,
`2 i (-1) ^ ν m ^ (1 - ν) (Ω(S) ω(m))_k`, written out: `4 i m cos (π k m / N) / √(2 i N)` for
`ν = 0` and `-4 sin (π k m / N) / √(2 i N)` for `ν = 1`. -/
noncomputable def stokes (ν N k m : ℕ) : ℂ :=
  (if ν = 0 then 4 * Complex.I * m * Complex.cos (Real.pi * k * m / N)
    else -4 * Complex.sin (Real.pi * k * m / N)) / (2 * Complex.I * N) ^ (1 / 2 : ℂ)

/-- Median resummation at angle `π / 2` reconstructs the Eichler integrals of the unary theta
series: the average of the two lateral Borel-Laplace sums, at the angles `π / 2 + ε` and
`π / 2 - ε`, is the Eichler integral, for all `τ` in the upper half-plane at which both sums are
defined (all small `ε > 0` qualify for a given `τ`). -/
theorem main : ∀ ν N k : ℕ, ν ≤ 1 → 1 ≤ N → ν ≤ k → k + ν ≤ N →
    ∃ (c : ℕ → ℂ) (B : ℂ → ℂ),
      IsAsymptoticExpansion (EIreg ν N k) c ∧
      IsBorelTransform (3 / 2 - ν) c (poles N) B ∧
      (∀ m : ℕ, 1 ≤ m →
        Tendsto (fun ξ : ℂ => (ξ - Real.pi * Complex.I * (m : ℂ) ^ 2 / (2 * N)) *
            (ξ ^ (((3 / 2 - ν : ℝ) : ℂ) - 1) * B ξ))
          (𝓝[≠] (Real.pi * Complex.I * (m : ℂ) ^ 2 / (2 * N)))
          (𝓝 (-stokes ν N k m / (2 * Real.pi * Complex.I)))) ∧
      ∀ τ : ℂ, 0 < τ.im → ∀ ε : ℝ, 0 < ε → ε < Real.pi / 2 →
        0 < (Complex.exp (-((Real.pi / 2 + ε : ℝ) * Complex.I)) * τ).re →
        0 < (Complex.exp (-((Real.pi / 2 - ε : ℝ) * Complex.I)) * τ).re →
        MeasureTheory.IntegrableOn (laplaceIntegrand (3 / 2 - ν) B (Real.pi / 2 + ε) τ)
          (Set.Ioi 0) ∧
        MeasureTheory.IntegrableOn (laplaceIntegrand (3 / 2 - ν) B (Real.pi / 2 - ε) τ)
          (Set.Ioi 0) ∧
        EIreg ν N k τ =
          (borelSum (3 / 2 - ν) B (Real.pi / 2 + ε) τ +
            borelSum (3 / 2 - ν) B (Real.pi / 2 - ε) τ) / 2 := by sorry

end OMA.S_arxiv_2608_08902_c2
