-- corrects: wp-minimum-overlap-problem
import Mathlib

/-!
Erdős minimum overlap problem, https://en.wikipedia.org/wiki/Minimum_overlap_problem
Credit: @pankajarm

Partial answer. The limit of `M(n)/n` exists, it is the infimum of the values `M(n)/n` over `n ≥ 1` (so every single
partition of some `{1, ..., 2n}` gives an upper bound for the limit), and it lies between `1/4` and `2/5`.
`M n` is the least `m` such that some partition `{1, ..., 2n} = A ∪ B` with `|A| = n` has all overlaps `M_k(A, B)` at
most `m`, which is the minimum over partitions of the maximum over `k`.
Existence of the limit is classical (Swinnerton-Dyer); the proof here replaces each integer by a block of `q`
integers. The two numerical bounds are weaker than the best known ones. The exact value of the limit stays open.
-/

namespace OMA.S_wp_minimum_overlap_problem_c2

open Finset Filter

/-- The number of times `k` occurs as a difference `a - b`, `a ∈ A`, `b ∈ B`. -/
def overlap (A B : Finset ℤ) (k : ℤ) : ℕ := #{p ∈ A ×ˢ B | p.1 - p.2 = k}

/-- Some partition of `{1, ..., 2n}` into `A` and its complement, both of size `n`, has all overlaps at most `m`. -/
def Good (n m : ℕ) : Prop :=
  ∃ A ⊆ Icc (1 : ℤ) (2 * n), #A = n ∧ ∀ k : ℤ, overlap A (Icc (1 : ℤ) (2 * n) \ A) k ≤ m

/-- The minimum overlap. -/
noncomputable def M (n : ℕ) : ℕ := sInf {m | Good n m}

theorem main : ∃ L : ℝ,
    Tendsto (fun n : ℕ => (M n : ℝ) / n) atTop (nhds L) ∧
    IsGLB {x : ℝ | ∃ n : ℕ, 0 < n ∧ x = (M n : ℝ) / n} L ∧
    1 / 4 ≤ L ∧ L ≤ 2 / 5 := by sorry

end OMA.S_wp_minimum_overlap_problem_c2
