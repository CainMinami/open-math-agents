-- corrects: mo-479069
import Mathlib

/-!
Smoothness of complex analytic subspaces, https://mathoverflow.net/questions/479069
Credit: @pankajarm
Partial answer on the cuspidal curve y^2 = x^3 in ℂ^2, proposed in a comment by Jason Starr as a counterexample.
Every holomorphic disc g with g(0) = 0 lying in the cusp near 0 has derivative 0 at 0, so the set of velocities of
holomorphic discs through the cusp point is {0}, of dimension 0, not 1. So the cusp does not satisfy the
question's second hypothesis, as Alex Wright suspected. The general question is not covered.
-/

namespace OMA.S_mo_479069_c2

/-- The cuspidal cubic `y^2 - x^3`. -/
def cusp (p : ℂ × ℂ) : ℂ := p.2 ^ 2 - p.1 ^ 3

/-- Velocities at `p` of holomorphic discs through `p` lying in the zero set of `f` near `0`. -/
def velocities (f : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : Set (ℂ × ℂ) :=
  {v | ∃ g : ℂ → ℂ × ℂ, g 0 = p ∧ AnalyticAt ℂ g 0 ∧
    (∀ᶠ t in nhds (0 : ℂ), f (g t) = 0) ∧ HasDerivAt g v 0}

theorem main : velocities cusp 0 = {0} := by
  sorry

end OMA.S_mo_479069_c2
