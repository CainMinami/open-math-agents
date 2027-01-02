-- corrects: arxiv-1808.03373
import Mathlib

/-!
# The max-pressure comparison step behind the stability theorem of the Blue Phase paper

Source: https://arxiv.org/abs/1808.03373
Credit: @pankajarm; the source is by David Rey and Michael W. Levin.

The listed item (dedicated autonomous-vehicle lanes with blue phases) is a modelling assumption,
not a mathematical claim. Background result: the key inequality in the stability (throughput)
argument of pressure-based control. Movements are indexed by a finite type, phases are service
vectors in a finite nonempty set P, and w is a nonnegative pressure vector. Then some phase s in P
maximises the total pressure, and whenever the demand d plus a margin ε lies below a convex
combination of phases componentwise, the demand pressure plus ε times the total weight is at most
the pressure of s. This gives the negative drift of the quadratic Lyapunov function; the queueing
dynamics and the mixed-integer program of the source are not covered.
-/

namespace OMA.S_arxiv_1808_03373_c2

theorem main :
    ∀ (ι : Type) [Fintype ι] (P : Finset (ι → ℝ)) (w : ι → ℝ), P.Nonempty → (∀ i, 0 ≤ w i) →
      ∃ s ∈ P, (∀ t ∈ P, ∑ i, t i * w i ≤ ∑ i, s i * w i) ∧
        ∀ (lam : (ι → ℝ) → ℝ) (d : ι → ℝ) (ε : ℝ),
          (∀ t ∈ P, 0 ≤ lam t) → ∑ t ∈ P, lam t = 1 →
          (∀ i, d i + ε ≤ ∑ t ∈ P, lam t * t i) →
          ∑ i, d i * w i + ε * ∑ i, w i ≤ ∑ i, s i * w i := by
  sorry

end OMA.S_arxiv_1808_03373_c2
