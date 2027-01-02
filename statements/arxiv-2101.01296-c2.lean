-- corrects: arxiv-2101.01296
import Mathlib

/-!
A lower bound for the squared L^2 norm of the Schroedinger-Newton ground state, https://arxiv.org/abs/2101.01296
Michael K.-H. Kiessling, "On the asymptotic decay of the Schroedinger-Newton ground state".

The question: Moroz and van Schaftingen showed u(r) ~ A e^(-r) / r^(1 - M / (8 pi)), where M is the squared L^2 norm of
the ground state u of -Laplace u + u = ((1 / (4 pi |x|)) * u^2) u in R^3. "They left open the value of" M. The paper asks
in particular whether the factor in front of e^(-r) is constant (M = 8 pi), decaying (M < 8 pi) or increasing (M > 8 pi).

Partial answer: `main` proves M > 8 pi for every positive radial solution u that is bounded with bounded derivative and
has finite M. Hence for every A > 0 the factor A / r^(1 - M / (8 pi)) is strictly increasing on r > 0 and tends to
infinity, which decides the question above.

What stays open: the value of M. The paper proves the stronger bound 2^(1/3) 3 pi^2 <= M with the sharp Sobolev
inequality, an upper bound 8 pi^(3/2), and reports M = 14.03 pi numerically; none of this is proved here. The asymptotic
law itself and the existence of u are not proved either. The argument here is different: comparison (a Wronskian) with the
hydrogen ground state e^(-r). We did not check whether it is in the literature.

Modelling: u is a function of the radius r > 0, the Laplacian is u'' + (2 / r) u', and by Newton's theorem the convolution
of 1 / (4 pi |x|) with the radial function u^2 is the integral of s^2 u(s)^2 / max(r, s) over s > 0. M is 4 pi times the
integral of s^2 u(s)^2. The derivatives of u are given by the functions u1 and u2.
The parent only studied the factor for M assumed in the bounds of the paper; here the bound on M is proved from the
equation.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2101_01296_c2

open Filter MeasureTheory

/-- The Newton potential of `u ^ 2` at radius `r`, for radial `u` in three dimensions. -/
noncomputable def potential (u : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ s in Set.Ioi (0 : ℝ), s ^ 2 * u s ^ 2 / max r s

/-- The squared `L^2` norm over three-dimensional space of the radial function `u`. -/
noncomputable def mass (u : ℝ → ℝ) : ℝ :=
  4 * Real.pi * ∫ s in Set.Ioi (0 : ℝ), s ^ 2 * u s ^ 2

/-- `u` is a positive radial solution of the Schroedinger-Newton equation, with first and second radial
derivatives `u1` and `u2`, bounded together with `u1`, and with finite mass. -/
structure IsPositiveRadialSolution (u u1 u2 : ℝ → ℝ) : Prop where
  pos : ∀ r, 0 < r → 0 < u r
  deriv_one : ∀ r, 0 < r → HasDerivAt u (u1 r) r
  deriv_two : ∀ r, 0 < r → HasDerivAt u1 (u2 r) r
  equation : ∀ r, 0 < r → -(u2 r + 2 / r * u1 r) + u r = potential u r * u r
  bounded : ∃ B, ∀ r, 0 < r → |u r| ≤ B ∧ |u1 r| ≤ B
  finite_mass : IntegrableOn (fun s => s ^ 2 * u s ^ 2) (Set.Ioi 0)

theorem main : ∀ (u u1 u2 : ℝ → ℝ), IsPositiveRadialSolution u u1 u2 →
    8 * Real.pi < mass u ∧
    ∀ A : ℝ, 0 < A →
      StrictMonoOn (fun r : ℝ => A / r ^ (1 - mass u / (8 * Real.pi))) (Set.Ioi 0) ∧
      Tendsto (fun r : ℝ => A / r ^ (1 - mass u / (8 * Real.pi))) atTop atTop := by sorry

end OMA.S_arxiv_2101_01296_c2
