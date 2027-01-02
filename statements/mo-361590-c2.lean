-- corrects: mo-361590
import Mathlib

/-!
Smallest enclosing semidisk, https://mathoverflow.net/questions/361590
Credit: @pankajarm
Partial answer for question 1: the least radius `r*` of a semidisk containing a finite planar set `S`
satisfies `diam S / 2 ≤ r* ≤ diam S`. (1) any enclosing semidisk of radius `r` has all pairwise distances
`≤ 2r`; (2) for `D ≥` all pairwise distances, the semidisk of radius `D` centred at a leftmost point of `S`,
facing right, contains `S`; (3) the lower bound is attained by every two-point set. So a diameter
computation gives a 2-approximation. Exact algorithms, and segments and sectors, are not covered.
A semidisk is `{x : ⟪u, x - c⟫ ≥ 0, ‖x - c‖ ≤ r}` with `u ≠ 0`; distances are Euclidean on `ℝ × ℝ`.
-/

namespace OMA.S_mo_361590_c2

/-- Squared Euclidean distance on `ℝ × ℝ`. -/
def sqd (x y : ℝ × ℝ) : ℝ := (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2

/-- `x` lies in the semidisk with centre `c`, inner normal `u` and radius `r`. -/
def InSemidisk (c u : ℝ × ℝ) (r : ℝ) (x : ℝ × ℝ) : Prop :=
  0 ≤ u.1 * (x.1 - c.1) + u.2 * (x.2 - c.2) ∧ sqd x c ≤ r ^ 2

theorem main :
    (∀ (S : Finset (ℝ × ℝ)) (c u : ℝ × ℝ) (r : ℝ), 0 ≤ r → (∀ x ∈ S, InSemidisk c u r x) →
      ∀ x ∈ S, ∀ y ∈ S, sqd x y ≤ (2 * r) ^ 2) ∧
    (∀ (S : Finset (ℝ × ℝ)) (D : ℝ), S.Nonempty → (∀ x ∈ S, ∀ y ∈ S, sqd x y ≤ D ^ 2) →
      ∃ c u : ℝ × ℝ, u ≠ 0 ∧ c ∈ S ∧ ∀ x ∈ S, InSemidisk c u D x) ∧
    (∀ a b : ℝ × ℝ, ∃ c u : ℝ × ℝ, u ≠ 0 ∧
      InSemidisk c u (Real.sqrt (sqd a b) / 2) a ∧ InSemidisk c u (Real.sqrt (sqd a b) / 2) b) := by
  sorry

end OMA.S_mo_361590_c2
