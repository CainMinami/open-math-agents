-- corrects: mo-393133
import Mathlib

/-!
"Snowflaked" Hausdorff metric, https://mathoverflow.net/questions/393133
Credit: @pankajarm
Background result on the question's `D_α(A,B) = max (sup_{b ∈ B} d_A(b)^α, sup_{a ∈ A} d_B(a)^α)`
on nonempty closed subsets of a compact metric space: for `0 < α ≤ 1`, `D_α` satisfies the triangle
inequality, while for every `α > 1` it fails already in `X = [0, 2]` with `A = {0}`, `B = {1}`,
`C = {2}` (the example from Cameron-Lyons' review comment). So `D_α` is a metric on `Comp(X)` for
`α ≤ 1` and need not be one for `α > 1`. The literature question (has `D_α` appeared before?) is
not covered.
-/

namespace OMA.S_mo_393133_c2

open Metric

/-- The question's `D_α(A,B) = max { sup_{b ∈ B} d_A(b)^α, sup_{a ∈ A} d_B(a)^α }`. -/
noncomputable def snowD {X : Type} [MetricSpace X] (α : ℝ) (A B : Set X) : ℝ :=
  max (⨆ b : B, infDist (b : X) A ^ α) (⨆ a : A, infDist (a : X) B ^ α)

theorem main :
    (∀ (X : Type) [MetricSpace X] [CompactSpace X] (α : ℝ), 0 < α → α ≤ 1 →
      ∀ A B C : Set X, IsClosed A → IsClosed B → IsClosed C →
        A.Nonempty → B.Nonempty → C.Nonempty →
        snowD α A C ≤ snowD α A B + snowD α B C) ∧
    (∀ α : ℝ, 1 < α → ∃ A B C : Set (Set.Icc (0 : ℝ) 2),
      IsClosed A ∧ IsClosed B ∧ IsClosed C ∧ A.Nonempty ∧ B.Nonempty ∧ C.Nonempty ∧
        snowD α A B + snowD α B C < snowD α A C) := by
  sorry

end OMA.S_mo_393133_c2
