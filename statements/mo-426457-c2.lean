-- corrects: mo-426457
import Mathlib

/-!
Semilinear elliptic equation, https://mathoverflow.net/questions/426457
Credit: @pankajarm
Partial answer: the one-dimensional case n = 1, for positive solutions with zero boundary values.
If f is locally Lipschitz and u > 0 solves u'' + f(u) = 0 on (a,b), is continuous on [a,b] and
vanishes at a and b, then u increases strictly up to the midpoint and decreases strictly after it,
so all superlevel sets {u ≥ c} are convex; no sign or concavity condition on f is needed.
"Locally Lipschitz" cannot be weakened to "continuous": for the explicit continuous f = `fbad`
there is such a positive solution with a superlevel set that is not convex.
Dimensions n ≥ 2 are not covered.
-/

namespace OMA.S_mo_426457_c2

open Set

/-- `u` is a positive solution of `u'' + f(u) = 0` on `(a,b)`, continuous on `[a,b]`, with
`u(a) = u(b) = 0`. -/
def IsPositiveSolution (f u : ℝ → ℝ) (a b : ℝ) : Prop :=
  ContinuousOn u (Icc a b) ∧ u a = 0 ∧ u b = 0 ∧ (∀ x ∈ Ioo a b, 0 < u x) ∧
    ∃ u' : ℝ → ℝ, ∀ x ∈ Ioo a b, HasDerivAt u (u' x) x ∧ HasDerivAt u' (-f (u x)) x

/-- A continuous function that is not Lipschitz near `1`. -/
noncomputable def fbad (s : ℝ) : ℝ :=
  if s ≤ 1 then 12 * Real.sqrt (1 - s) else 16 * (s - 1) - 12 * Real.sqrt (s - 1)

theorem main :
    (∀ (f u : ℝ → ℝ) (a b : ℝ), a < b → LocallyLipschitz f → IsPositiveSolution f u a b →
      StrictMonoOn u (Icc a ((a + b) / 2)) ∧ StrictAntiOn u (Icc ((a + b) / 2) b) ∧
        ∀ c : ℝ, Convex ℝ {x ∈ Icc a b | c ≤ u x}) ∧
    (Continuous fbad ∧ ∃ (u : ℝ → ℝ) (a b : ℝ), a < b ∧ IsPositiveSolution fbad u a b ∧
      ∃ c : ℝ, ¬ Convex ℝ {x ∈ Icc a b | c ≤ u x}) := by sorry

end OMA.S_mo_426457_c2
