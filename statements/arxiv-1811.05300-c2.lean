-- corrects: arxiv-1811.05300
import Mathlib

/-!
# Thermodynamic entropy solutions of the quasilinear wave equation: the Clausius inequality alone does not give uniqueness

Source: https://arxiv.org/abs/1811.05300 (Stefano Marchesani and Stefano Olla, 2018-11-13)
Credit: @pankajarm

## The question

System on `[0,T] × [0,1]`: `r_t = p_x`, `p_t = τ(r)_x`, `p(t,0) = 0`, `τ(r(t,1)) = τb(t)`.

Abstract: "Furthermore, these solutions satisfy the Clausius inequality: the change of the free
energy is bounded by the work done by the boundary tension. In this sense they are the correct
thermodynamic solutions, and we conjecture their uniqueness."

The problem text on Left to Solve defines a thermodynamic entropy solution as an `L^2`-valued weak
solution that satisfies the boundary conditions in the weak sense of the paper and the Clausius
inequality, and asks: "For given initial data and given `τb`, is the thermodynamic entropy
solution unique?" It accepts "a proof of uniqueness under the assumptions of the paper, or two
different such solutions with the same data".

## What is stated

This is the FULL question in the form just quoted, and the answer is no: the conjecture is false
if the Clausius inequality is the only selection rule. For every `T > 0` there are a tension `τ`
with all the assumptions of the paper (`τ ∈ C^3`, `0 < c₁ ≤ τ' ≤ c₂`, `τ''` without zeros, `τ''` and
`τ'''` in `L^2 ∩ L^∞`, primitive `F` with `(c₁/2) r^2 ≤ F ≤ (c₂/2) r^2`), a constant boundary tension
`τb`, initial data in `L^2` that are compatible with the boundary conditions, and two thermodynamic
entropy solutions on `[0,T]` with these data whose strains `r(t,·)` and `r'(t,·)` are not almost
everywhere equal at any time `t` in `(0,T]`.

Conventions. A solution is a measurable function, bounded in time with values in `L^2(0,1)`, that has
the initial data, satisfies the two weak equations of the introduction of the paper at every time `t`
in `[0,T]`, is Lipschitz in time when tested against a `C^1` function of `x`, and satisfies the
Clausius inequality at every `t` in `[0,T]`, with the work `W(t)` written as in the paper. A test
function in `C^1([0,T] × [0,1])` is the restriction of a `C^1` function on the plane that vanishes on
the line `x = 1` (first equation) or `x = 0` (second equation). "Compatible" means that
`p₀ = 0` near `x = 0` and `τ(r₀) = τb(0)` near `x = 1`. In the theorem `τ` depends on `T`.

Not covered: a later version of the abstract says that the constructed solutions satisfy "beside the
local Lax entropy condition, the Clausius inequality". The second solution here has a jump that
produces energy, so it is not expected to satisfy the local Lax condition (this is not part of the
Lean statement). Uniqueness of the solutions that satisfy the local Lax condition too is not decided
here and stays open.

## How it is settled

The example is explicit, up to one number found by the intermediate value theorem. Take
`τ(r) = ε^2 (2 r + √(1 + r^2) - 1)`, `p₀ = 0` for `x < 1/2`, and `r₀ = 0` for `x < 1/2`,
`r₀ = -255/32` for `x > 1/2`, with `p₀` for `x > 1/2` such that one shock leaves `x = 1/2` to the
right. That single shock is the first solution, and it loses energy at a fixed rate. In the second
solution three more jumps leave the corner `x = 0`, `t = 0`. From left to right the strain takes the
values `ρ`, `-3/4`, `3/4`, `0`, where `0 < ρ ≤ 1/10` is chosen such that `p = 0` at the left end. The
speeds are ordered because `τ` is convex. One of the three jumps produces energy, but together they
produce less than the shock at `x = 1/2` loses, so the Clausius inequality, which only sees the total
over `[0,1]`, still holds. The number `ε` is small so that the jumps do not meet and do not
reach the right end before time `T`. In Lean the weak equations follow from the jump conditions and
the formula for the derivative of an integral with moving end point.

That an energy inequality for the whole interval does not select shocks is a familiar effect for
hyperbolic systems. We have not seen this example for the boundary value problem of the paper in
print, and the construction above is ours.

## Earlier work

The parent `arxiv-1811.05300` states derivative identities for the heat kernels (4.26) and (4.27) of
the existence proof. Review issue 197121 by CydeWeys, confirmed by mradon1337 and jswiergo, points out
that this is not the uniqueness conjecture.
-/

namespace OMA.S_arxiv_1811_05300_c2

open MeasureTheory

/-- The assumptions of the paper on the tension `τ`, with the constants `c₁`, `c₂` and the
primitive `F` of `τ`: `τ` is `C^3`, `0 < c₁ ≤ τ' ≤ c₂`, `τ''` has no zero, `τ''` and `τ'''` are in
`L^2(ℝ) ∩ L^∞(ℝ)`, `F' = τ`, and `(c₁/2) r^2 ≤ F r ≤ (c₂/2) r^2`. -/
def AdmissibleTension (τ F : ℝ → ℝ) (c₁ c₂ : ℝ) : Prop :=
  0 < c₁ ∧ ContDiff ℝ 3 τ ∧ (∀ r, c₁ ≤ deriv τ r ∧ deriv τ r ≤ c₂) ∧
  (∀ r, iteratedDeriv 2 τ r ≠ 0) ∧
  MemLp (iteratedDeriv 2 τ) 2 ∧ MemLp (iteratedDeriv 2 τ) ⊤ ∧
  MemLp (iteratedDeriv 3 τ) 2 ∧ MemLp (iteratedDeriv 3 τ) ⊤ ∧
  (∀ r, HasDerivAt F (τ r) r) ∧ ∀ r, c₁ / 2 * r ^ 2 ≤ F r ∧ F r ≤ c₂ / 2 * r ^ 2

/-- The initial data are in `L^2(0,1)` and compatible with the boundary conditions: `p₀ = 0` near
`x = 0` and `τ (r₀) = τb 0` near `x = 1`. -/
def AdmissibleData (τ τb r₀ p₀ : ℝ → ℝ) : Prop :=
  MemLp r₀ 2 (volume.restrict (Set.Icc 0 1)) ∧ MemLp p₀ 2 (volume.restrict (Set.Icc 0 1)) ∧
  (∀ᶠ x in nhdsWithin 0 (Set.Ioi 0), p₀ x = 0) ∧
  ∀ᶠ x in nhdsWithin 1 (Set.Iio 1), τ (r₀ x) = τb 0

/-- The free energy of a profile `(r, p)` on `[0,1]`. -/
noncomputable def freeEnergy (F r p : ℝ → ℝ) : ℝ := ∫ x in (0 : ℝ)..1, (p x ^ 2 / 2 + F (r x))

/-- The work `W(t)` done by the boundary tension `τb` up to time `t`, as in the paper. -/
noncomputable def work (τb r₀ : ℝ → ℝ) (r : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  -(∫ s in (0 : ℝ)..t, deriv τb s * ∫ x in (0 : ℝ)..1, r s x)
    + τb t * (∫ x in (0 : ℝ)..1, r t x) - τb 0 * ∫ x in (0 : ℝ)..1, r₀ x

/-- `(r, p)` is a thermodynamic entropy solution on `[0,T] × [0,1]` with initial data `(r₀, p₀)`
and boundary tension `τb`: a measurable function that is bounded in time with values in `L^2(0,1)`,
has the initial data, satisfies the two weak equations of the paper (which contain the boundary
conditions) for all `C^1` test functions, is Lipschitz in time when tested against a `C^1` function
of `x`, and satisfies the Clausius inequality at every time. -/
def IsThermodynamicSolution (T : ℝ) (τ F τb r₀ p₀ : ℝ → ℝ) (r p : ℝ → ℝ → ℝ) : Prop :=
  Measurable (Function.uncurry r) ∧ Measurable (Function.uncurry p) ∧
  (∃ C : ℝ, ∀ t ∈ Set.Icc 0 T, MemLp (r t) 2 (volume.restrict (Set.Icc 0 1)) ∧
    MemLp (p t) 2 (volume.restrict (Set.Icc 0 1)) ∧
    ∫ x in (0 : ℝ)..1, (r t x ^ 2 + p t x ^ 2) ≤ C) ∧
  r 0 =ᵐ[volume.restrict (Set.Icc 0 1)] r₀ ∧ p 0 =ᵐ[volume.restrict (Set.Icc 0 1)] p₀ ∧
  (∀ φ : ℝ → ℝ → ℝ, ContDiff ℝ 1 (Function.uncurry φ) → (∀ t, φ t 1 = 0) →
    ∀ t ∈ Set.Icc 0 T,
      (∫ x in (0 : ℝ)..1, φ t x * r t x) - ∫ x in (0 : ℝ)..1, φ 0 x * r₀ x =
        ∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..1,
          (deriv (fun s' => φ s' x) s * r s x - deriv (φ s) x * p s x)) ∧
  (∀ ψ : ℝ → ℝ → ℝ, ContDiff ℝ 1 (Function.uncurry ψ) → (∀ t, ψ t 0 = 0) →
    ∀ t ∈ Set.Icc 0 T,
      (∫ x in (0 : ℝ)..1, ψ t x * p t x) - ∫ x in (0 : ℝ)..1, ψ 0 x * p₀ x =
        (∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..1,
          (deriv (fun s' => ψ s' x) s * p s x - deriv (ψ s) x * τ (r s x)))
        + ∫ s in (0 : ℝ)..t, ψ s 1 * τb s) ∧
  (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → ∃ K,
    LipschitzOnWith K (fun t => ∫ x in (0 : ℝ)..1, φ x * r t x) (Set.Icc 0 T) ∧
    LipschitzOnWith K (fun t => ∫ x in (0 : ℝ)..1, φ x * p t x) (Set.Icc 0 T)) ∧
  ∀ t ∈ Set.Icc 0 T, freeEnergy F (r t) (p t) - freeEnergy F r₀ p₀ ≤ work τb r₀ r t

theorem main : ∀ T : ℝ, 0 < T →
    ∃ (τ F : ℝ → ℝ) (c₁ c₂ : ℝ) (τb r₀ p₀ : ℝ → ℝ) (r p r' p' : ℝ → ℝ → ℝ),
      AdmissibleTension τ F c₁ c₂ ∧ (∃ b : ℝ, ∀ t, τb t = b) ∧ AdmissibleData τ τb r₀ p₀ ∧
      IsThermodynamicSolution T τ F τb r₀ p₀ r p ∧
      IsThermodynamicSolution T τ F τb r₀ p₀ r' p' ∧
      ∀ t ∈ Set.Ioc 0 T, ¬ r t =ᵐ[volume.restrict (Set.Icc 0 1)] r' t := by
  sorry

end OMA.S_arxiv_1811_05300_c2
