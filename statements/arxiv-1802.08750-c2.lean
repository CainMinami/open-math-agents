-- corrects: arxiv-1802.08750
import Mathlib

/-!
# Spectral stability of traveling fronts for nonlinear hyperbolic equations of bistable type: nonlinear stability can only hold up to a translate

Source: https://arxiv.org/abs/1802.08750 (C. Lattanzio, C. Mascia, R. G. Plaza, C. Simeoni, 2018)
Credit: @pankajarm

## The question
The equation is tau u_tt + g(u, tau) u_t = u_xx + f(u), with f of bistable type. A front is a solution U(x - ct) with
U(-infinity) = 0 and U(+infinity) = 1. From the abstract: 'This result is a first step in a more general program pertaining to the
nonlinear stability of the fronts under small perturbations, a problem which remains open.' From the last section: 'We regard
the nonlinear stability of the hyperbolic fronts of equations of the form (1) as an important open problem'.

## What is stated
This is a PARTIAL result, about the form that a nonlinear stability theorem can take; it does not prove nonlinear stability.
1. For all tau, c and all functions f, g, every translate U(x - ct + h) of a front of class C^2 solves the equation.
2. If moreover U' and U'' are bounded, then the front is not asymptotically stable in the naive sense: for every eps > 0 there
   is a C^2 solution u whose initial data are eps-close to those of the front, uniformly in x (u, u_x and u_t at t = 0), and
   for which sup_x |u(x, t) - U(x - ct)| does not tend to 0. So a stability theorem for such data has to allow a shift.
3. The telegrapher case g = 1, f(u) = kappa u (1 - u)(u - alpha), with tau ≥ 0, kappa > 0, 0 < alpha < 1. The explicit logistic
   profile U(y) = 1/(1 + exp(-ky)), with k = sqrt(kappa/2 + tau kappa^2 (alpha - 1/2)^2) and c = kappa (alpha - 1/2)/k, is a front;
   c^2 tau < 1; U is strictly increasing with values in (0, 1); U(y) ≤ exp(ky) and 1 - U(y) ≤ exp(-ky); U' and U'' are bounded;
   and this front is not asymptotically stable in the naive sense of 2.
Not covered: the open problem itself, namely that solutions starting near a front converge to some translate of it. Nothing is
said here about other perturbations than translates, about other norms, about existence of solutions of the initial value
problem, or about uniqueness of the front or its speed. In 1 and 2 the existence of a front is a hypothesis; 3 supplies examples.

## How it is settled
1 is the chain rule. For 2 take u(x, t) = U(x - ct + h) with h small: the mean value theorem makes the data close, and the
distance to the front is the same at all times, and it is not zero, since a function with period h cannot have the limits
0 and 1. For 3, U' = k U (1 - U), and the profile equation becomes two equations for k and c. The paper (in the example on the
telegrapher case) finds the same profile, with the speed in a rescaled variable; its printed speed sqrt(2/kappa) (alpha - 1/2)
lacks a factor kappa compared with its own two equations, and the value of c used here is checked directly. Translation invariance is standard and is
mentioned in the paper; only the Lean proof is new.

## Earlier work
The parent statement is the elementary real inequality (67) of Lemma 10 of the paper, which the paper proves, and not the open
question. This was pointed out in review issue 265063 by CydeWeys. Everything here is elementary.
-/

namespace OMA.S_arxiv_1802_08750_c2

/-- u(x, t) is a solution of class C^2, on the whole plane, of tau u_tt + g(u) u_t = u_xx + f(u). -/
def IsSolution (τ : ℝ) (g f : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 (fun p : ℝ × ℝ => u p.1 p.2) ∧
  ∀ x t : ℝ, τ * deriv (deriv (fun s => u x s)) t + g (u x t) * deriv (fun s => u x s) t =
    deriv (deriv (fun y => u y t)) x + f (u x t)

/-- U is the profile of a front of speed c: (1 - c^2 tau) U'' + c g(U) U' + f(U) = 0, with limits 0 and 1. -/
def IsFront (τ : ℝ) (g f : ℝ → ℝ) (c : ℝ) (U : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 U ∧
  (∀ y : ℝ, (1 - c ^ 2 * τ) * deriv (deriv U) y + c * g (U y) * deriv U y + f (U y) = 0) ∧
  Filter.Tendsto U Filter.atBot (nhds 0) ∧ Filter.Tendsto U Filter.atTop (nhds 1)

/-- U' and U'' are bounded. -/
def BoundedDerivs (U : ℝ → ℝ) : Prop :=
  ∃ M : ℝ, ∀ y : ℝ, |deriv U y| ≤ M ∧ |deriv (deriv U) y| ≤ M

/-- Asymptotic stability without a shift: all solutions with initial data uniformly close to those of the front (in u, u_x and
u_t) converge, uniformly in x, to the front U(x - ct) itself. -/
def NaivelyStable (τ : ℝ) (g f : ℝ → ℝ) (c : ℝ) (U : ℝ → ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ u : ℝ → ℝ → ℝ, IsSolution τ g f u →
    (∀ x : ℝ, |u x 0 - U x| < ε ∧ |deriv (fun y => u y 0) x - deriv U x| < ε ∧
      |deriv (fun s => u x s) 0 - deriv (fun s => U (x - c * s)) 0| < ε) →
    ∀ η : ℝ, 0 < η → ∃ T : ℝ, ∀ t : ℝ, T ≤ t → ∀ x : ℝ, |u x t - U (x - c * t)| < η

/-- The cubic bistable reaction function. -/
def cubic (κ α : ℝ) (u : ℝ) : ℝ := κ * u * (1 - u) * (u - α)

/-- The logistic profile of rate k. -/
noncomputable def logistic (k : ℝ) (y : ℝ) : ℝ := 1 / (1 + Real.exp (-(k * y)))

/-- The rate of the explicit front. -/
noncomputable def rate (τ κ α : ℝ) : ℝ := Real.sqrt (κ / 2 + τ * κ ^ 2 * (α - 1 / 2) ^ 2)

/-- The speed of the explicit front. -/
noncomputable def speed (τ κ α : ℝ) : ℝ := κ * (α - 1 / 2) / rate τ κ α

theorem main :
    (∀ (τ : ℝ) (g f : ℝ → ℝ) (c : ℝ) (U : ℝ → ℝ), IsFront τ g f c U →
      (∀ h : ℝ, IsSolution τ g f (fun x t => U (x - c * t + h))) ∧
      (BoundedDerivs U → ¬ NaivelyStable τ g f c U)) ∧
    (∀ τ κ α : ℝ, 0 ≤ τ → 0 < κ → 0 < α → α < 1 →
      IsFront τ (fun _ => 1) (cubic κ α) (speed τ κ α) (logistic (rate τ κ α)) ∧
      speed τ κ α ^ 2 * τ < 1 ∧
      StrictMono (logistic (rate τ κ α)) ∧
      (∀ y : ℝ, 0 < logistic (rate τ κ α) y ∧ logistic (rate τ κ α) y < 1 ∧
        logistic (rate τ κ α) y ≤ Real.exp (rate τ κ α * y) ∧
        1 - logistic (rate τ κ α) y ≤ Real.exp (-(rate τ κ α * y))) ∧
      BoundedDerivs (logistic (rate τ κ α)) ∧
      ¬ NaivelyStable τ (fun _ => 1) (cubic κ α) (speed τ κ α) (logistic (rate τ κ α))) := by
  sorry

end OMA.S_arxiv_1802_08750_c2
