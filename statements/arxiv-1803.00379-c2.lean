-- corrects: arxiv-1803.00379
import Mathlib

/-!
Global analytic solutions of the semiconductor Boltzmann-Dirac-Benney equation with relaxation time
approximation: existence, decay and uniqueness in the case of a constant equilibrium.
Source: https://arxiv.org/abs/1803.00379 (Marcel Braukhoff, 2018)
Credit: @Harry-Jing

What the source asks. For Boltzmann-Dirac-Benney type equations, whose interaction potential is the
density itself, only local existence and ill-posedness results were known; the source says that a global
existence result is still missing and sets out to prove one for
  ∂_t f + ∇ε(p) · ∇_x f - U ∇_x ρ_f(x,t) · ∇_p f = (F_λ(p) - f) / τ,  x ∈ ℝ^d, p ∈ 𝕋^d, t > 0,
with ρ_f(x,t) = ∫ f(x,p,t) dp, ε(p) = -2 ε₀ ∑_i cos(2π p_i), F_λ(p) = 1 / (η + exp(-λ₀ - λ₁ ε(p))):
if τ > 0 is small and the initial datum is analytic and close to F_λ, there is a unique global
analytic solution, and it converges exponentially fast to F_λ. For the collisionless Vlasov-Dirac-Benney
equation (ε(p) = |p|^2/2, p ∈ ℝ^d, right-hand side 0) the source says that global existence is open.

What this edition states. A partial answer: the source's theorem on global solutions (the second theorem
of its section Main results) in the case λ₁ = 0, which the source singles out as the simplest version of
the relaxation time approximation and for which it gives its own function spaces C_b^∞ and C_b^0 (sup
norms, no decay in x). Then F_λ is the constant 1 / (η + exp(-λ₀)). In every dimension d, for all
ν, ε > 0 there is τ₀ > 0 such that, for every smooth datum f₀ on ℝ^d × 𝕋^d with
∑_n ν^n / n! · sup ‖D^n (f₀ - F_λ)‖ ≤ ε and every τ in (0, τ₀), the equation has a global classical
solution f on [0,∞) with f(0) = f₀; f(t) is real analytic in (x,p), with a complex strip of width at
least c / (1 + t^2); |f - F_λ| ≤ C exp(-t/τ), also on that strip; and f is the only solution that is
analytic in (x,p) uniformly on compact time intervals. The constants τ₀, C, c depend only on
d, ε₀, U, η, λ₀, ν, ε. The source claims this for some small ν and ε; here ν and ε are arbitrary.

Whose result. The theorem is Braukhoff's (link above). The proof in the proof file is this edition's own.

What the earlier statement got wrong. It stated an algebraic commutator identity, a lemma of the source;
it contained neither the equation nor global existence.

What is NOT covered. The case λ₁ > 0 (non-constant equilibrium, Sobolev norms H^k_x L^2_p), the Lipschitz
dependence of the solution on the datum, the more general abstract theorem of the source, and the
Vlasov-Dirac-Benney equation without collisions, whose global existence problem is not touched by this
statement.

Conventions. ℝ^d is Fin d → ℝ with the sup norm. Functions on 𝕋^d are functions of p ∈ ℝ^d that are
1-periodic in each coordinate, and the integral over 𝕋^d is the integral over [0,1]^d. A classical
solution is jointly C^1 on [0,∞) × ℝ^d × ℝ^d (one-sided time derivative at t = 0), has a differentiable
density, and satisfies the equation at every point. D^n is the n-th Fréchet derivative in (x,p) with its
operator norm; this sum is at most the source's sum over multi-indices, so the smallness assumption here
is the weaker one. Real analyticity is expressed by a bounded holomorphic extension to a complex strip.
-/

namespace OMA.S_arxiv_1803_00379_c2

open MeasureTheory
open scoped ContDiff

/-- Positions in ℝ^d, and momenta in ℝ^d; functions of the momentum are 1-periodic in each coordinate,
so that they are functions on the torus B = 𝕋^d. -/
abbrev Sp (d : ℕ) : Type := Fin d → ℝ

/-- The dispersion relation ε(p) = -2 ε₀ ∑_i cos(2π p_i). -/
noncomputable def bandEnergy {d : ℕ} (ε₀ : ℝ) (p : Sp d) : ℝ :=
  -2 * ε₀ * ∑ i, Real.cos (2 * Real.pi * p i)

/-- The equilibrium F_λ(p) = 1 / (η + exp(-λ₀ - λ₁ ε(p))) (Fermi-Dirac for η = 1, Maxwell-Boltzmann for η = 0). -/
noncomputable def fermiDirac {d : ℕ} (η ε₀ l₀ l₁ : ℝ) (p : Sp d) : ℝ :=
  1 / (η + Real.exp (-l₀ - l₁ * bandEnergy ε₀ p))

/-- The i-th partial derivative of a function on ℝ^d. -/
noncomputable def partialD {d : ℕ} (i : Fin d) (g : Sp d → ℝ) (x : Sp d) : ℝ :=
  fderiv ℝ g x (Pi.single i 1)

/-- The macroscopic density ρ_g(x) = ∫_B g(x,p) dp, an integral over the unit cell [0,1]^d of the torus. -/
noncomputable def density {d : ℕ} (g : Sp d → Sp d → ℝ) (x : Sp d) : ℝ :=
  ∫ p in Set.Icc (0 : Sp d) 1, g x p

/-- `g(x,p)` is 1-periodic in every coordinate of the momentum p: a function on ℝ^d × 𝕋^d. -/
def PeriodicMom {d : ℕ} (g : Sp d → Sp d → ℝ) : Prop :=
  ∀ x p i, g x (p + Pi.single i 1) = g x p

/-- `f` (a function of t, x, p) is a global classical solution, with initial datum `f₀`, of
∂_t f + ∇ε(p) · ∇_x f - U ∇_x ρ_f · ∇_p f = (F - f) / τ for t ≥ 0, x ∈ ℝ^d, p ∈ 𝕋^d. -/
def IsGlobalSolution {d : ℕ} (ε₀ U τ : ℝ) (F : Sp d → ℝ) (f₀ : Sp d → Sp d → ℝ)
    (f : ℝ → Sp d → Sp d → ℝ) : Prop :=
  (∀ x p, f 0 x p = f₀ x p) ∧
  ContDiffOn ℝ 1 (fun z : ℝ × Sp d × Sp d => f z.1 z.2.1 z.2.2) (Set.Ici 0 ×ˢ Set.univ) ∧
  (∀ t, 0 ≤ t → PeriodicMom (f t)) ∧
  (∀ t, 0 ≤ t → Differentiable ℝ (density (f t))) ∧
  ∀ t, 0 ≤ t → ∀ x p,
    derivWithin (fun s => f s x p) (Set.Ici 0) t
      + ∑ i, partialD i (bandEnergy ε₀) p * partialD i (fun y => f t y p) x
      - U * ∑ i, partialD i (density (f t)) x * partialD i (f t x) p
      = (F p - f t x p) / τ

/-- The analytic norm ∑_n ν^n / n! · sup_{x,p} ‖D^n h(x,p)‖, with values in [0,∞]. -/
noncomputable def analyticNorm {d : ℕ} (ν : ℝ) (h : Sp d → Sp d → ℝ) : ENNReal :=
  ∑' n : ℕ, ENNReal.ofReal (ν ^ n / (n.factorial : ℝ)) *
    ⨆ z : Sp d × Sp d, ‖iteratedFDeriv ℝ n (fun w : Sp d × Sp d => h w.1 w.2) z‖ₑ

/-- `h` is real analytic with radius at least `r` and bound `M`: it extends to a holomorphic function,
bounded by `M`, on the strip |Im x_i| < r, |Im p_i| < r of ℂ^d × ℂ^d. -/
def AnalyticBound {d : ℕ} (r M : ℝ) (h : Sp d → Sp d → ℝ) : Prop :=
  ∃ G : (Fin d → ℂ) × (Fin d → ℂ) → ℂ,
    DifferentiableOn ℂ G {z | ∀ i, |(z.1 i).im| < r ∧ |(z.2 i).im| < r} ∧
    (∀ z, (∀ i, |(z.1 i).im| < r ∧ |(z.2 i).im| < r) → ‖G z‖ ≤ M) ∧
    ∀ x p, G (fun i => (x i : ℂ), fun i => (p i : ℂ)) = (h x p : ℂ)

/-- `f(t) - F` is analytic in (x,p), uniformly for t in compact time intervals. -/
def LocallyUniformlyAnalytic {d : ℕ} (F : Sp d → ℝ) (f : ℝ → Sp d → Sp d → ℝ) : Prop :=
  ∀ T : ℝ, 0 < T → ∃ r M : ℝ, 0 < r ∧
    ∀ t, 0 ≤ t → t ≤ T → AnalyticBound r M (fun x p => f t x p - F p)

theorem main : ∀ (d : ℕ) (ε₀ U η l₀ : ℝ), 0 < U → 0 ≤ η → ∀ ν ε : ℝ, 0 < ν → 0 < ε →
    ∃ τ₀ C c : ℝ, 0 < τ₀ ∧ 0 < c ∧
    ∀ f₀ : Sp d → Sp d → ℝ,
      ContDiff ℝ ∞ (fun z : Sp d × Sp d => f₀ z.1 z.2) → PeriodicMom f₀ →
      analyticNorm ν (fun x p => f₀ x p - fermiDirac η ε₀ l₀ 0 p) ≤ ENNReal.ofReal ε →
      ∀ τ : ℝ, 0 < τ → τ < τ₀ →
      ∃ f : ℝ → Sp d → Sp d → ℝ,
        IsGlobalSolution ε₀ U τ (fermiDirac η ε₀ l₀ 0) f₀ f ∧
        LocallyUniformlyAnalytic (fermiDirac η ε₀ l₀ 0) f ∧
        (∀ t, 0 ≤ t → AnalyticBound (c / (1 + t ^ 2)) (C * Real.exp (-t / τ))
          (fun x p => f t x p - fermiDirac η ε₀ l₀ 0 p)) ∧
        (∀ t, 0 ≤ t → ∀ x p, |f t x p - fermiDirac η ε₀ l₀ 0 p| ≤ C * Real.exp (-t / τ)) ∧
        ∀ g : ℝ → Sp d → Sp d → ℝ,
          IsGlobalSolution ε₀ U τ (fermiDirac η ε₀ l₀ 0) f₀ g →
          LocallyUniformlyAnalytic (fermiDirac η ε₀ l₀ 0) g →
          ∀ t, 0 ≤ t → g t = f t := by sorry

end OMA.S_arxiv_1803_00379_c2
