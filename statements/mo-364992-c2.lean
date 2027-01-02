-- corrects: mo-364992
import Mathlib

/-!
Two closed Lagrangians embedded in ℝ²ⁿ can be shifted to intersect at two points, https://mathoverflow.net/questions/364992
Credit: @pankajarm
Background result for the "linear shift" step only (first contact). For any nonempty compact sets
`L₁, L₂ ⊆ ℝ²ⁿ` (so in particular closed Lagrangian submanifolds) and any direction `v ≠ 0` there is a
translation `w` such that `L₁` and `L₂ + w` meet, lie on the two sides of a hyperplane `⟪·, v⟫ = c`,
and become disjoint after every further shift by `t • v`, `t > 0`. This is a partial result: the
Lagrangian condition is not used, and the small Lagrangian perturbation and the count of exactly two
intersection points (Polterovich's claim) are not covered. `ℝ²ⁿ` is `EuclideanSpace ℝ (Fin (2 * n))`.
-/

namespace OMA.S_mo_364992_c2

theorem main : ∀ (n : ℕ) (L₁ L₂ : Set (EuclideanSpace ℝ (Fin (2 * n))))
    (v : EuclideanSpace ℝ (Fin (2 * n))),
    IsCompact L₁ → IsCompact L₂ → L₁.Nonempty → L₂.Nonempty → v ≠ 0 →
    ∃ (w : EuclideanSpace ℝ (Fin (2 * n))) (c : ℝ),
      (L₁ ∩ (fun y => y + w) '' L₂).Nonempty ∧
      (∀ x ∈ L₁, inner ℝ x v ≤ c) ∧ (∀ y ∈ L₂, c ≤ inner ℝ (y + w) v) ∧
      ∀ t : ℝ, 0 < t → Disjoint L₁ ((fun y => y + (w + t • v)) '' L₂) := by
  sorry

end OMA.S_mo_364992_c2
