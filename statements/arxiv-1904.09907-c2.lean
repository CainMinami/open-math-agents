-- corrects: arxiv-1904.09907
import Mathlib

/-!
# The shift map on ω*: a fixed-point-free permutation, like its inverse

Source: https://arxiv.org/abs/1904.09907
Credit: @pankajarm; the question (is it consistent that the shift and its inverse are
isomorphic) is from Will Brian, building on van Douwen.

Points of `ω* = βω \ ω` are modelled as ultrafilters on `ℕ` finer than the cofinite filter;
the shift `σ` is the image under `n ↦ n + 1` and the candidate inverse is the image under
`n ↦ n - 1`. This is a background result: `main` proves that `σ` maps `ω*` to itself, that
`n ↦ n - 1` inverts it on `ω*` on both sides, and that no power `σ^k` with `k ≥ 1` has a fixed
point (so `σ` and `σ⁻¹` share these invariants). Whether `σ` and `σ⁻¹` can be isomorphic
(the consistency question) is not covered; topology on `ω*` is not modelled.
-/

namespace OMA.S_arxiv_1904_09907_c2

/-- The points of `ω*`: nonprincipal ultrafilters on `ℕ`. -/
def IsRemainder (U : Ultrafilter ℕ) : Prop := (U : Filter ℕ) ≤ Filter.cofinite

/-- The shift map by `k` steps. -/
def shiftBy (k : ℕ) (U : Ultrafilter ℕ) : Ultrafilter ℕ := U.map (fun n => n + k)

/-- The candidate inverse of the shift. -/
def unshift (U : Ultrafilter ℕ) : Ultrafilter ℕ := U.map (fun n => n - 1)

theorem main : ∀ U : Ultrafilter ℕ, IsRemainder U →
    IsRemainder (shiftBy 1 U) ∧ IsRemainder (unshift U) ∧
    unshift (shiftBy 1 U) = U ∧ shiftBy 1 (unshift U) = U ∧
    ∀ k : ℕ, 1 ≤ k → shiftBy k U ≠ U := by sorry

end OMA.S_arxiv_1904_09907_c2
