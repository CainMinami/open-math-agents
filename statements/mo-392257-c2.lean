-- corrects: mo-392257
import Mathlib

/-!
Union of all the entire curves in a complex manifold, https://mathoverflow.net/questions/392257
Credit: @pankajarm
Partial answer: Robert Bryant's comment, now with the connectedness of `X` that the question
requires. `X = {(x, y) ∈ ℂ² | ‖y‖ < 3, and ‖y‖ < 1 when ‖x‖ ≤ 1}` (the comment's `|x| < 1`
made `|x| ≤ 1` so that `X` is open) is open and connected; the union of the images of the
non-constant holomorphic maps `ℂ → X` is `{‖y‖ < 1}`, has nonempty interior, and misses
`(2, 2) ∈ X` (by Liouville's theorem, as in the comment). This `X` is not compact; the question for compact `X` is not covered.
-/

namespace OMA.S_mo_392257_c2

/-- Bryant's domain. -/
def X : Set (ℂ × ℂ) := {p | ‖p.2‖ < 3 ∧ (‖p.1‖ ≤ 1 → ‖p.2‖ < 1)}

/-- The non-constant holomorphic maps `ℂ → X`. -/
def S : Set (ℂ → ℂ × ℂ) :=
  {f | Differentiable ℂ f ∧ (∀ z, f z ∈ X) ∧ ∃ a b, f a ≠ f b}

theorem main :
    IsOpen X ∧ IsConnected X ∧ (⋃ f ∈ S, Set.range f) = {p : ℂ × ℂ | ‖p.2‖ < 1} ∧
      (interior (⋃ f ∈ S, Set.range f)).Nonempty ∧
      ((2, 2) : ℂ × ℂ) ∈ X ∧ ((2, 2) : ℂ × ℂ) ∉ ⋃ f ∈ S, Set.range f := by sorry

end OMA.S_mo_392257_c2
