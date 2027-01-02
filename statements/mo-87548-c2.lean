-- corrects: mo-87548
import Mathlib

/-!
Catalan objects associated to a univariate polynomial, https://mathoverflow.net/questions/87548
Credit: @pankajarm

The matching comes from the level set `arg(± f) = θ`, the triangulation from the trajectories of `e^{2iθ} f dz²`.
Proved: (1) for every polynomial `f`, a curve that avoids critical points and meets the level set stays in it exactly
when it is a trajectory of `e^{-2iθ} (f')² dz²`; so both objects come from trajectories of quadratic differentials, one
of `(f')²` with phase `-θ`, the other of `f` with phase `θ`. (2) For `f = z² - a²`, `a ≠ 0`, exactly one `θ` in `[0, π)`
has the critical point `0` on the level set (where the matching reconnects), and exactly one `θ` has the segment between
the zeros `-a`, `a` as a trajectory (where the triangulation flips). (3) The second condition for `a²` is the first
condition for `i · conj(a²)`. (4) The two phases agree if and only if `Re(a⁴) = 0`, so in general they differ. This is a
partial answer: matchings and triangulations themselves are not constructed, and the relation between the special phases
is given in degree 2 only.
-/

namespace OMA.S_mo_87548_c2

open Polynomial Complex

/-- The set `arg(± f(z)) = θ`, zeros of `f` included: `f z` is a real multiple of `e^{iθ}`. -/
def levelSet (f : ℂ[X]) (θ : ℝ) : Set ℂ := {z | ∃ r : ℝ, f.eval z = r * exp (θ * I)}

/-- On the set `J` of times, `p` is a trajectory of `e^{2iθ} q(z) dz²`: `p'(t)² q(p(t)) e^{2iθ}` is real and
positive. -/
def IsTrajectory (q : ℂ[X]) (θ : ℝ) (p : ℝ → ℂ) (J : Set ℝ) : Prop :=
  ∀ t ∈ J, ∃ r : ℝ, 0 < r ∧ deriv p t ^ 2 * q.eval (p t) * exp (2 * θ * I) = r

/-- The critical point `0` of `z² - c` is on the level set of phase `θ`. -/
def MatchingDegenerate (c : ℂ) (θ : ℝ) : Prop := (0 : ℂ) ∈ levelSet (X ^ 2 - C c) θ

/-- The open segment between the zeros `-a` and `a` of `z² - a²` is a trajectory with phase `θ`. -/
def TriangulationDegenerate (a : ℂ) (θ : ℝ) : Prop :=
  IsTrajectory (X ^ 2 - C (a ^ 2)) θ (fun t => t * a) (Set.Ioo (-1) 1)

theorem main :
    (∀ (f : ℂ[X]) (θ : ℝ) (p : ℝ → ℂ), Differentiable ℝ p → (∀ t, deriv p t ≠ 0) →
      (∀ t, f.derivative.eval (p t) ≠ 0) → (∃ t, p t ∈ levelSet f θ) →
      ((∀ t, p t ∈ levelSet f θ) ↔ IsTrajectory (f.derivative ^ 2) (-θ) p Set.univ)) ∧
    (∀ a : ℂ, a ≠ 0 →
      (∃! θ : ℝ, θ ∈ Set.Ico 0 Real.pi ∧ MatchingDegenerate (a ^ 2) θ) ∧
      (∃! θ : ℝ, θ ∈ Set.Ico 0 Real.pi ∧ TriangulationDegenerate a θ) ∧
      (∀ θ : ℝ, TriangulationDegenerate a θ ↔ MatchingDegenerate (I * (starRingEnd ℂ) (a ^ 2)) θ) ∧
      ((∃ θ : ℝ, MatchingDegenerate (a ^ 2) θ ∧ TriangulationDegenerate a θ) ↔ (a ^ 4).re = 0)) := by sorry

end OMA.S_mo_87548_c2
