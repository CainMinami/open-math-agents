-- corrects: arxiv-1801.07206
import Mathlib

/-!
# Pseudo-backstepping for the Korteweg-de Vries equation: the second order feedback law with the first order and nonlinear terms

Source: https://arxiv.org/abs/1801.07206 (Türker Özsarı and Ahmet Batal, January 2018)
Credit: @pankajarm

## The question
Abstract: 'We also consider a second order feedback law acting at the right Dirichlet boundary condition. We show that this
approach works if the main equation includes only the third order term, while the same problem remains open if the main equation
involves the first order and/or the nonlinear term(s).'
Section 4.2 states the law: u(0,t) = 0, u_x(L,t) = 0, u(L,t) = u_xx(L,t). Its last remark says: 'the case of more general
equations with the first order term u_x and/or the nonlinear term u u_x remain interesting open problems.'

## What is stated
This is a PARTIAL result: stabilization is proved for lengths L < 2π, for classical solutions, and for small data when the
nonlinear term is present.
1. For every L > 0, every complex eigenvalue of the operator A u = -u''' - u' with the boundary conditions
   u(0) = u'(L) = u(L) - u''(L) = 0 has negative real part.
2. For 0 < L < 2π there are constants C, γ > 0 depending only on L such that every classical solution of u_t + u_x + u_xxx = 0
   under the feedback law satisfies ∫ u(t)^2 ≤ C e^(-γ t) ∫ u(0)^2 for all t ≥ 0.
3. For 0 < L < 2π there are constants C, γ, δ > 0 depending only on L such that every classical solution of
   u_t + u_x + u_xxx + u u_x = 0 under the feedback law with ∫ u(0)^2 ≤ δ satisfies the same bound.
A classical solution is a function that is continuous on [0,∞) × [0,L], has for t > 0 the derivatives u_t, u_x, u_xx, u_xxx in
the open interval, all extending continuously to (0,∞) × [0,L], and satisfies the equation and the boundary conditions for t > 0.
Not covered: lengths L ≥ 2π (there only item 1 is proved, and item 1 by itself is not a decay statement); large data for the
nonlinear equation; existence of solutions, which is not claimed here; solutions in a weaker sense.

## How it is settled
Item 1: the energy identity forces u(L) = u'(0) = 0 when the real part is not negative; then u, u' and u'' all vanish at L and
u = 0 by uniqueness for linear differential equations. Items 2 and 3: the weighted energy ∫ φ u^2 with
φ(x) = K + tan(a (x - L/2)) / a, where 1/2 < a < π / L and K is large. Integration by parts and completing a square with the
factor u_x + 2 a tan(a (x - L/2)) u leave the multiple (1 - 4 a^2) φ' u^2, which is negative. The traces at the ends are
absorbed by K. The cubic terms are absorbed when the L^2 norm is small, and a small weighted energy stays small.

## Earlier work
The parent statement is the energy estimate (2.19)-(2.20) of the paper for the linear target system, derived from an abstract
energy inequality, so it concerns a case the paper settles itself and not the second order feedback law. Review issue 223497
by jswiergo and mradon1337. The energy identity used in item 1 is displayed in the paper. Weighted energies are a standard tool
for this equation; no priority is claimed for the argument.
-/

namespace OMA.S_arxiv_1801_07206_c2

open Set

/-- `lam` is an eigenvalue of `A u = -u''' - u'` on `(0, L)` with `u(0) = u'(L) = u(L) - u''(L) = 0`. The functions `p`, `q`, `r`
are the first three derivatives of the eigenfunction `u`, continuous up to the end points. -/
def IsEigenvalue (L : ℝ) (lam : ℂ) : Prop :=
  ∃ u p q r : ℝ → ℂ,
    (ContinuousOn u (Icc 0 L) ∧ ContinuousOn p (Icc 0 L) ∧ ContinuousOn q (Icc 0 L) ∧ ContinuousOn r (Icc 0 L)) ∧
    (∀ x ∈ Ioo 0 L, HasDerivAt u (p x) x ∧ HasDerivAt p (q x) x ∧ HasDerivAt q (r x) x) ∧
    (∀ x ∈ Ioo 0 L, -r x - p x = lam * u x) ∧
    (u 0 = 0 ∧ p L = 0 ∧ u L = q L) ∧
    ∃ x ∈ Icc 0 L, u x ≠ 0

/-- `u` (time first, then space) is a classical solution of `u_t + u_x + u_xxx + κ u u_x = 0` on `(0, L)` for `t > 0`
with the second order feedback law `u(0,t) = 0`, `u_x(L,t) = 0`, `u(L,t) = u_xx(L,t)`. -/
def IsClassicalSolution (κ L : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∃ ut ux uxx uxxx : ℝ → ℝ → ℝ,
    ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ Icc 0 L) ∧
    (ContinuousOn (Function.uncurry ut) (Ioi 0 ×ˢ Icc 0 L) ∧ ContinuousOn (Function.uncurry ux) (Ioi 0 ×ˢ Icc 0 L) ∧
      ContinuousOn (Function.uncurry uxx) (Ioi 0 ×ˢ Icc 0 L) ∧
      ContinuousOn (Function.uncurry uxxx) (Ioi 0 ×ˢ Icc 0 L)) ∧
    (∀ t > 0, ∀ x ∈ Ioo 0 L, HasDerivAt (fun s => u s x) (ut t x) t ∧ HasDerivAt (u t) (ux t x) x ∧
      HasDerivAt (ux t) (uxx t x) x ∧ HasDerivAt (uxx t) (uxxx t x) x) ∧
    (∀ t > 0, ∀ x ∈ Ioo 0 L, ut t x + ux t x + uxxx t x + κ * (u t x * ux t x) = 0) ∧
    (∀ t > 0, u t 0 = 0 ∧ ux t L = 0 ∧ u t L = uxx t L)

theorem main :
    (∀ L : ℝ, 0 < L → ∀ lam : ℂ, IsEigenvalue L lam → lam.re < 0) ∧
    (∀ L : ℝ, 0 < L → L < 2 * Real.pi → ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧
      ∀ u : ℝ → ℝ → ℝ, IsClassicalSolution 0 L u → ∀ t : ℝ, 0 ≤ t →
        ∫ x in (0 : ℝ)..L, u t x ^ 2 ≤ C * Real.exp (-γ * t) * ∫ x in (0 : ℝ)..L, u 0 x ^ 2) ∧
    (∀ L : ℝ, 0 < L → L < 2 * Real.pi → ∃ C γ δ : ℝ, 0 < C ∧ 0 < γ ∧ 0 < δ ∧
      ∀ u : ℝ → ℝ → ℝ, IsClassicalSolution 1 L u → ∫ x in (0 : ℝ)..L, u 0 x ^ 2 ≤ δ → ∀ t : ℝ, 0 ≤ t →
        ∫ x in (0 : ℝ)..L, u t x ^ 2 ≤ C * Real.exp (-γ * t) * ∫ x in (0 : ℝ)..L, u 0 x ^ 2) := by
  sorry

end OMA.S_arxiv_1801_07206_c2
