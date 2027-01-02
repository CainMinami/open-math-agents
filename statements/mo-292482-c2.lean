-- corrects: mo-292482
import Mathlib

/-!
Gagliardo-Niremberg inequality on annuli (proof), https://mathoverflow.net/questions/292482
Credit: @pankajarm
This is a partial answer: it settles Q2 (why `u - ū` and not `u`), following Adrián González Pérez's comment.
On every annulus `D = {r < |x| < R}` in `ℝ^d` (`d ≥ 1`), for every admissible `p, q, τ` and every `a ∈ (0, 1]`,
the inequality with `u` in place of `u - ū` fails for every constant `C`, witnessed by `u ≡ 1` (smooth, zero
gradient). Norms are `L D s f = (∫_D |f|^s)^(1/s)`. Q1, the proof of the inequality for `u - ū` when
`1/p - 1/d ≤ 0`, is not covered.
-/

namespace OMA.S_mo_292482_c2

open MeasureTheory

/-- The open annulus `{x : r < ‖x‖ < R}` in `ℝ^d`. -/
def ann (d : ℕ) (r R : ℝ) : Set (EuclideanSpace ℝ (Fin d)) := {x | r < ‖x‖ ∧ ‖x‖ < R}

/-- `(∫_D |u|^s)^(1/s)`. -/
noncomputable def L {X : Type} [MeasureSpace X] (D : Set X) (s : ℝ) (u : X → ℝ) : ℝ :=
  (∫ x in D, |u x| ^ s) ^ (1 / s)

theorem main :
    ∀ (d : ℕ), 1 ≤ d → ∀ (r R p q a τ : ℝ), 0 < r → r < R → 1 ≤ p → 1 ≤ q → 0 < a → a ≤ 1 → 0 < τ →
      1 / τ = a * (1 / p - 1 / d) + (1 - a) / q →
      ∀ C : ℝ, ∃ u : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ⊤ u ∧
        C * L (ann d r R) p (fun x => ‖fderiv ℝ u x‖) ^ a * L (ann d r R) q u ^ (1 - a) <
          L (ann d r R) τ u := by
  sorry

end OMA.S_mo_292482_c2
