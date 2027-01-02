-- corrects: arxiv-2404.11550
import Mathlib

/-!
Modular resurgent structures, https://arxiv.org/abs/2404.11550
Credit: @Harry-Jing

What the source asks. V. Fantini and C. Rella define modular resurgent series and propose two main conjectures about
them. Conjecture 1: let g be a q-series on the upper half-plane, q = exp(2 pi i y); if the Mellin transform of g is an
L-function and the asymptotic expansion of g as y tends to 0, Im y > 0, has a modular resurgent structure, then the
median resummation of this expansion reconstructs g.

What this edition states (the question itself, for Conjecture 1). Conjecture 1, with the definitions written in the
paper, is false. The result is the contributor's own; it is not in the paper.

Reason. With the paper's definition (Definition 3.1: an L-function is the meromorphic continuation of an absolutely
convergent Dirichlet series with an Euler product), two different q-series can satisfy all the hypotheses and have the
same asymptotic expansion, so that one median sum would have to equal both. The first is
g(y) = sum over a of chi(a) log(1 + q^a), chi the odd character modulo 4, with L-function
L(s, chi) (1 - 2^(-s)) zeta(s + 1); its Borel transform has simple poles at i pi m / 4. The second has the Euler
factor at 2 of this L-function multiplied by E(2^(-s)), where E is an entire function, not constant, with E(2^n) = 1
for every n at least 0; this changes g and no coefficient of its expansion at 0. So the conjecture needs a further
hypothesis on the L-function, such as a functional equation of a fixed type; the paper itself says, after the
conjectures, that more assumptions on the L-functions may be needed.

What the earlier statement got wrong. It stated only the elementary bounds of equation (30) on the coefficients of an
absolutely convergent Dirichlet series, a background fact, and no conjecture of the paper.

What is NOT covered. Conjecture 2 (holomorphic quantum modularity), Conjectures 3 and 4 (the versions over the
rational numbers), and any version of Conjecture 1 with additional hypotheses; the theorems of the paper that verify
the conjectures for its examples are not affected.

Conventions. The hypotheses are stated in a form at least as strong as in the paper, so that the negation is at least as
strong: the coefficients of g are exactly multiplicative; the L-functions are meromorphic on the whole plane; the
expansion holds in every closed subsector of the upper half-plane; the singularities in the Borel plane are simple
poles; the lateral Borel-Laplace sums converge. One point is a reading of the paper: the Stokes constants have an Euler
product up to a nonzero constant factor. This is how the paper uses the word in its main example, the spectral trace of
local P^2, where S(-m) = S(m) is a rational multiple of the square root of 3 times i: there S(m) and -S(-m) cannot both
have first coefficient 1. The Mellin transform of the sum of R(m) q^m along the imaginary axis is (2 pi)^(-s) Gamma(s)
times the sum of R(m) / m^s (proof of Proposition 3.3 of the paper), so the hypothesis on the Mellin transform is a
condition on this Dirichlet series. A Stokes constant may be zero. The constant term b(0) of the expansion has the Dirac
mass as Borel transform and is added to the Laplace integral.
-/

namespace OMA.S_arxiv_2404_11550_c2

open Complex Filter Topology Asymptotics

/-- The q-series `∑_{m ≥ 1} R m * q ^ m`, where `q = exp (2 π i y)`, as a function of `y`. -/
noncomputable def qSeries (R : ℕ → ℂ) (y : ℂ) : ℂ :=
  ∑' m : ℕ, R (m + 1) * cexp (2 * Real.pi * I * ((m + 1 : ℕ) : ℂ) * y)

/-- The sequence `a 1, a 2, ...` is the coefficient sequence of an L-function (Definition 3.1 of the paper), with
normalisation constant `c`: `a = c * f` with `f` multiplicative (this is the Euler product), the Dirichlet series
`∑ a m / m ^ s` converges absolutely in some right half-plane, and its sum continues to a meromorphic function on the
whole complex plane. -/
def IsLFunction (c : ℂ) (a : ℕ → ℂ) : Prop :=
  (∃ f : ℕ → ℂ, f 1 = 1 ∧ (∀ m n : ℕ, m.Coprime n → f (m * n) = f m * f n) ∧ ∀ m : ℕ, 1 ≤ m → a m = c * f m) ∧
  ∃ (α : ℝ) (L : ℂ → ℂ), (∀ s : ℂ, α < s.re → LSeriesSummable a s ∧ L s = LSeries a s) ∧
    ∀ s : ℂ, MeromorphicAt L s

/-- The formal power series `∑ b n * y ^ n` is the asymptotic expansion of `g` as `y → 0` with `Im y > 0`: for every
`N`, the error after the terms of degree less than `N` is `O (|y| ^ N)`, in each closed subsector of the upper
half-plane. -/
def IsAsymptoticExpansion (g : ℂ → ℂ) (b : ℕ → ℂ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ N : ℕ,
    (fun y : ℂ => g y - ∑ n ∈ Finset.range N, b n * y ^ n)
      =O[𝓝[{y : ℂ | 0 < y.im ∧ δ * ‖y‖ ≤ y.im}] 0] (fun y : ℂ => ‖y‖ ^ N)

/-- `B` is the Borel transform of `∑ b n * y ^ n` (without the constant term `b 0`, whose Borel transform is the Dirac
mass at the origin), continued analytically from a neighbourhood of `0`, where it is the convergent series
`∑_{n ≥ 1} b n / (n - 1)! * ζ ^ (n - 1)`, to the complement of the points `A * m`, `m` a nonzero integer. -/
def IsBorelTransform (b : ℕ → ℂ) (A : ℂ) (B : ℂ → ℂ) : Prop :=
  (∀ᶠ ζ in 𝓝 (0 : ℂ), HasSum (fun n : ℕ => b (n + 1) / (n.factorial : ℂ) * ζ ^ n) (B ζ)) ∧
  ∀ ζ : ℂ, (∀ m : ℤ, m ≠ 0 → ζ ≠ A * m) → AnalyticAt ℂ B ζ

/-- Modular resurgent structure (Definition 3.2 of the paper), in the case of simple poles: the Borel transform `B` of
`∑ b n * y ^ n` has its singularities in the tower `A * m`, `m` a nonzero integer; at `A * m` it is
`- S m / (2 π i (ζ - A * m))` plus a regular function, so that `S m` is the Stokes constant; and the Stokes constants
are the coefficients of two L-functions, `∑_{m > 0} S m / m ^ s` and `- ∑_{m > 0} S (-m) / m ^ s`. -/
def HasModularResurgentStructure (b : ℕ → ℂ) (A : ℂ) (S : ℤ → ℂ) (B : ℂ → ℂ) : Prop :=
  A ≠ 0 ∧ IsBorelTransform b A B ∧
  (∀ m : ℤ, m ≠ 0 → ∃ h : ℂ → ℂ, AnalyticAt ℂ h (A * m) ∧
    ∀ᶠ ζ in 𝓝[≠] (A * m), B ζ = - S m / (2 * Real.pi * I * (ζ - A * m)) + h ζ) ∧
  (∃ c : ℂ, c ≠ 0 ∧ IsLFunction c (fun m : ℕ => S m)) ∧
  (∃ c : ℂ, c ≠ 0 ∧ IsLFunction c (fun m : ℕ => - S (-(m : ℤ))))

/-- The integrand of the Laplace transform of `B` at the point `y` along the ray of angle `φ`, parametrised by
`ζ = t * exp (i φ)`, `t > 0`. -/
noncomputable def laplaceIntegrand (B : ℂ → ℂ) (φ : ℝ) (y : ℂ) (t : ℝ) : ℂ :=
  cexp (-(t * cexp (I * φ)) / y) * B (t * cexp (I * φ)) * cexp (I * φ)

/-- The Borel-Laplace sum at angle `φ` of the power series with constant term `b0` and Borel transform `B`. -/
noncomputable def borelLaplaceSum (b0 : ℂ) (B : ℂ → ℂ) (φ : ℝ) (y : ℂ) : ℂ :=
  b0 + ∫ t in Set.Ioi (0 : ℝ), laplaceIntegrand B φ y t

/-- The median resummation across the ray of angle `θ`: the mean of the two lateral Borel-Laplace sums, at the angles
`θ + ε` and `θ - ε`. -/
noncomputable def medianSum (b0 : ℂ) (B : ℂ → ℂ) (θ ε : ℝ) (y : ℂ) : ℂ :=
  (borelLaplaceSum b0 B (θ + ε) y + borelLaplaceSum b0 B (θ - ε) y) / 2

/-- Conjecture 1 of the paper. Let `g = qSeries R` be a q-series whose Mellin transform is an L-function, and suppose
that its asymptotic expansion `∑ b n * y ^ n` as `y → 0`, `Im y > 0`, has a modular resurgent structure with
singularities at `A * m`, where `A` has argument `θ`. Then the median resummation across the ray of angle `θ`
reconstructs `g` at every `y` with `Im y > 0` and `Re (exp (-i θ) y) > 0`. The existence of the two lateral
Borel-Laplace sums is added to the hypotheses, which only makes the conjecture weaker. -/
def MedianResummationConjecture : Prop :=
  ∀ (R : ℕ → ℂ) (b : ℕ → ℂ) (A : ℂ) (θ : ℝ) (S : ℤ → ℂ) (B : ℂ → ℂ),
    IsLFunction 1 R →
    IsAsymptoticExpansion (qSeries R) b →
    HasModularResurgentStructure b A S B →
    0 ≤ θ → θ < Real.pi → A = ‖A‖ * cexp (I * θ) →
    (∀ y : ℂ, 0 < y.im → 0 < (cexp (-(I * θ)) * y).re → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      MeasureTheory.IntegrableOn (laplaceIntegrand B (θ + ε) y) (Set.Ioi 0) ∧
      MeasureTheory.IntegrableOn (laplaceIntegrand B (θ - ε) y) (Set.Ioi 0)) →
    ∀ y : ℂ, 0 < y.im → 0 < (cexp (-(I * θ)) * y).re →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), medianSum (b 0) B θ ε y = qSeries R y

/-- Conjecture 1 of the paper, with the definitions above, is false. -/
theorem main : ¬ MedianResummationConjecture := by sorry

end OMA.S_arxiv_2404_11550_c2
