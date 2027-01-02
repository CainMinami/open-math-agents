-- corrects: arxiv-2510.16412
import Mathlib

/-!
The Guedj-Zeriahi conjecture on rescaled Orlicz norms over high energy classes is false,
https://arxiv.org/abs/2510.16412
Credit: @Harry-Jing

Source. V. Guedj and A. Zeriahi, High energy plurisubharmonic classes, study the classes E_chi(Omega) of
plurisubharmonic functions on a bounded strongly pseudoconvex domain Omega in C^n. To answer Bedford's problem
(describe the range of the Monge-Ampere operator on bounded plurisubharmonic functions) they set
kappa(mu, chi) := sup over phi in E_chi(Omega), phi not 0, of ||phi||_{L_chi(mu/2)} / ||phi||_{L_chi(mu)},
and state the conjecture (the one the abstract refers to): kappa(mu, chi) < 1 for every weight chi and every
positive Radon measure mu such that E_chi(Omega) is contained in L_chi(mu). Their integral characterization of the
range (Theorem C) is proved under this hypothesis.

This edition. It states the conjecture itself with its true answer, which is negative: for Omega the unit disc of C
(so n = 1), there are a weight and a Radon measure mu on Omega with E_chi(Omega) contained in L_chi(mu) and
kappa(mu, chi) = 1. The counterexample is our own; it is not in the paper. In the proof the weight is the
exponential one, h(t) = e^t - 1, and mu has density 2 L / (1 + L^2)^2 / |z|^2 with L = log (1/|z|).

The earlier statement was Lemma 1.4 of the paper, an auxiliary fact on Young functions, and not the conjecture.

Not covered: Bedford's problem itself stays open. Only the hypothesis of the conditional Theorem C is refuted, for the
disc; whether its integral characterization of the range still holds is not decided here. No counterexample is given
for domains in C^n with n at least 2. For polynomial weights the paper notes that kappa < 1.

Conventions. A weight chi is given by its Young function h, chi(t) = - h(-t). In dimension one the Monge-Ampere
measure of u is dd^c u = (1/(2 pi)) Laplacian(u), in the sense of distributions. Functions are defined on all of C
but only their values on the disc are used; elements of E_chi take values in [-oo, 0], hence the type EReal. Orlicz
norms take values in [0, +oo], with value +oo when no positive number is admissible.
-/

namespace OMA.S_arxiv_2510_16412_c2

open MeasureTheory Filter Topology Laplacian
open scoped ENNReal

/-- The domain Omega: the open unit disc of the complex plane, a bounded strongly pseudoconvex domain of C^1. -/
def Disc : Set ℂ := Metric.ball 0 1

/-- `h` is the Young function of a weight `chi(t) = - h(-t)` in the class W^+ of the paper: `h` is convex and
increasing on `[0, +oo)`, `h(0) = 0`, `h'(0) = 1` (right derivative) and `h(s)/s → +oo`. Values of `h` at negative
numbers are irrelevant. -/
structure IsWeight (h : ℝ → ℝ) : Prop where
  convex : ConvexOn ℝ (Set.Ici 0) h
  increasing : StrictMonoOn h (Set.Ici 0)
  map_zero : h 0 = 0
  deriv_zero : HasDerivWithinAt h 1 (Set.Ici 0) 0
  superlinear : Tendsto (fun s => h s / s) atTop atTop

/-- A Radon measure on the disc: a Borel measure which is finite on the compact subsets of the disc. -/
def IsRadonOnDisc (μ : Measure ℂ) : Prop := ∀ K : Set ℂ, K ⊆ Disc → IsCompact K → μ K < ⊤

/-- The value `h(x)` for `x` in `[0, +oo]`, with `h(+oo) = +oo`. -/
noncomputable def ext (h : ℝ → ℝ) (x : ℝ≥0∞) : ℝ≥0∞ :=
  if x = ⊤ then ⊤ else ENNReal.ofReal (h x.toReal)

/-- The integral of `h(|f| / l)` over the disc with respect to `μ`. -/
noncomputable def modular (h : ℝ → ℝ) (μ : Measure ℂ) (f : ℂ → EReal) (l : ℝ) : ℝ≥0∞ :=
  ∫⁻ z in Disc, ext h ((f z).abs / ENNReal.ofReal l) ∂μ

/-- Membership in the Orlicz space `L_h(μ)` over the disc: `f` is measurable and the integral of `h(|f| / l)` is finite
for some `l > 0`. -/
def MemOrlicz (h : ℝ → ℝ) (μ : Measure ℂ) (f : ℂ → EReal) : Prop :=
  AEMeasurable f (μ.restrict Disc) ∧ ∃ l : ℝ, 0 < l ∧ modular h μ f l < ⊤

/-- The Luxemburg norm of `f` in `L_h(μ)`: the infimum of the `l > 0` such that the integral of `h(|f| / l)` is at
most `1`. -/
noncomputable def luxNorm (h : ℝ → ℝ) (μ : Measure ℂ) (f : ℂ → EReal) : ℝ≥0∞ :=
  ⨅ (l : ℝ) (_ : 0 < l) (_ : modular h μ f l ≤ 1), ENNReal.ofReal l

/-- `ν` is the Monge-Ampere measure `dd^c u` of `u` on the disc (dimension one): `ν` is carried by the disc and
`2 pi ν` is the Laplacian of `u` in the sense of distributions, tested against all smooth functions with compact
support in the disc. -/
structure IsMongeAmpere (u : ℂ → ℝ) (ν : Measure ℂ) : Prop where
  carried : ν Discᶜ = 0
  weak : ∀ θ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ → tsupport θ ⊆ Disc →
    ∫ z in Disc, u z * (Δ θ) z = 2 * Real.pi * ∫ z, θ z ∂ν

/-- `u` is a test function, `u ∈ T(Omega)`, with Monge-Ampere measure `ν`: `u` is plurisubharmonic (in dimension one:
subharmonic, that is upper semicontinuous with the sub-mean value property on circles), bounded and negative
on the disc, has boundary values `0`, and `ν = dd^c u` has finite total mass. -/
structure IsTest (u : ℂ → ℝ) (ν : Measure ℂ) : Prop where
  usc : UpperSemicontinuousOn u Disc
  submean : ∀ (c : ℂ) (r : ℝ), 0 < r → Metric.closedBall c r ⊆ Disc → u c ≤ Real.circleAverage u c r
  bounded : ∃ B : ℝ, ∀ z ∈ Disc, |u z| ≤ B
  nonpos : ∀ z ∈ Disc, u z ≤ 0
  boundary : ∀ ζ : ℂ, ‖ζ‖ = 1 → Tendsto u (𝓝[Disc] ζ) (𝓝 0)
  mongeAmpere : IsMongeAmpere u ν
  finite_mass : ν Set.univ < ⊤

/-- The high energy class `E_chi(Omega)`: the decreasing limits `φ` on the disc of sequences of test functions `u j`
whose energies `E_chi(u j)`, the Luxemburg norms of `u j` with respect to their own Monge-Ampere measures `ν j`, are
bounded. Such a limit is plurisubharmonic as soon as it is not identically `-oo`, which is the first condition. -/
def EnergyClass (h : ℝ → ℝ) : Set (ℂ → EReal) :=
  {φ | (∃ z ∈ Disc, φ z ≠ ⊥) ∧ ∃ (u : ℕ → ℂ → ℝ) (ν : ℕ → Measure ℂ),
    (∀ j, IsTest (u j) (ν j)) ∧
    (∀ z ∈ Disc, Antitone fun j => u j z) ∧
    (∀ z ∈ Disc, Tendsto (fun j => (u j z : EReal)) atTop (𝓝 (φ z))) ∧
    ⨆ j, luxNorm h (ν j) (fun z => (u j z : EReal)) < ⊤}

/-- The constant `kappa(μ, chi)` of the paper: the supremum over the nonzero `φ` in `E_chi(Omega)` of the quotient
of the norms of `φ` in `L_chi(μ/2)` and in `L_chi(μ)`. -/
noncomputable def kappa (h : ℝ → ℝ) (μ : Measure ℂ) : ℝ≥0∞ :=
  ⨆ (φ : ℂ → EReal) (_ : φ ∈ EnergyClass h) (_ : ∃ z ∈ Disc, φ z ≠ 0),
    luxNorm h ((2 : ℝ≥0∞)⁻¹ • μ) φ / luxNorm h μ φ

/-- The conjecture that `kappa(μ, chi) < 1` whenever `E_chi(Omega) ⊆ L_chi(μ)` fails on the unit disc: there is a
weight and a Radon measure satisfying the hypothesis for which `kappa(μ, chi) = 1`. -/
theorem main : ∃ (h : ℝ → ℝ) (μ : Measure ℂ), IsWeight h ∧ IsRadonOnDisc μ ∧
    (∀ φ ∈ EnergyClass h, MemOrlicz h μ φ) ∧ kappa h μ = 1 := by sorry

end OMA.S_arxiv_2510_16412_c2
