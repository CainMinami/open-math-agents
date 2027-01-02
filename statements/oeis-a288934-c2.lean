-- corrects: oeis-a288934
import Mathlib

/-!
Clark Kimberling, OEIS A288934 and A288932 (OEIS Foundation, CC BY-SA 4.0).
https://oeis.org/A288934 and https://oeis.org/A288932

Encode 10 by its width 2 and a single 1 by width 1. Each block starts
with its only 1. The terminal 00 produces 10 followed by 00, and the
other blocks transform independently as 10 ↦ 10 10 1 and 1 ↦ 1.
Thus after k+1 passes from 00 the blocks before the terminal 00 are
B_k B_{k-1} ... B_0, where B_k is the k-fold image of 10.
Since B_{k+1} = B_k B_k [1], these leading blocks are nested and
B_n contains at least n blocks. Summing the first n-1 widths therefore
locates the n-th 1 in the infinite word. The strict upper bound in the
entry needs an equality at index 1.
-/

namespace OMA.S_oeis_a288934_c2
open Filter Topology

def widths : ℕ → List ℕ
  | 0 => [2]
  | k + 1 => widths k ++ (widths k ++ [1])

def a (n : ℕ) : ℕ := ((widths n).take (n - 1)).sum + 1

theorem main : Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 (3 / 2)) ∧
    3 / 2 - (a 1 : ℝ) / 1 = 1 / 2 ∧
    ∀ n : ℕ, 2 ≤ n →
      -2 / 3 < 3 / 2 - (a n : ℝ) / n ∧ 3 / 2 - (a n : ℝ) / n < 1 / 2 := by
  sorry

end OMA.S_oeis_a288934_c2
