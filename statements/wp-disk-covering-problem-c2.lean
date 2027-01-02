-- corrects: wp-disk-covering-problem
import Mathlib

/-!
Disk covering problem, https://en.wikipedia.org/wiki/Disk_covering_problem
Credit: @pankajarm
The problem itself stays open; this is a partial answer: it determines `r(1)` and `r(2)`, the least radius
`r` such that `n` closed disks of radius `r` cover the closed unit disk, for `n = 1, 2`: both equal `1`
(standard facts: a disk of radius less than `1` contains no two antipodal points of the unit circle, and the
circle is connected). It also proves radius `1` suffices for every `n ≥ 1`. The values for `n ≥ 3` (for example
`r(3) = √3/2`) are not covered. `IsCoveringRadius` is the parent statement's definition, unchanged (centers in the
Euclidean plane, possibly coinciding). The parent proved only that the least radius exists, without a value.
-/

namespace OMA.S_wp_disk_covering_problem_c2

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- `n` closed disks of radius `radius` cover the closed unit disk. -/
def IsCoveringRadius (n : ℕ) (radius : ℝ) : Prop :=
  ∃ center : Fin n → Plane,
    Metric.closedBall (0 : Plane) 1 ⊆ ⋃ i, Metric.closedBall (center i) radius

theorem main :
    (∀ n : ℕ, 0 < n → IsCoveringRadius n 1) ∧
    IsLeast {radius | IsCoveringRadius 1 radius} 1 ∧
    IsLeast {radius | IsCoveringRadius 2 radius} 1 := by sorry

end OMA.S_wp_disk_covering_problem_c2
