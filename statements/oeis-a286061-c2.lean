-- corrects: oeis-a286061
import Mathlib

/-!
OEIS A286061, Clark Kimberling, https://oeis.org/A286061 (CC BY-SA 4.0).
Group A286059 into blocks ending at each successive one. The symbols 3, 2, 1
stand for 001, 01, 1 respectively. Starting with 00 the first pass gives 001.
The rules 00 → 001 and 1 → 011 (copy unmatched zeros) act independently
on these blocks since each ends in 1. Their images are 001|01|1, 001|1,
and 01|1. Thus each symbol gives the gap to the next one, including the
initial gap from position zero. Iterates are nested prefixes since the
image of 3 starts with 3, and each pass at least doubles their length.
We resolve the limit and characterize exactly where the proposed bound holds.
-/

namespace OMA.S_oeis_a286061_c2
open Filter Topology

def expand : ℕ → List ℕ
  | 3 => [3,2,1]
  | 1 => [2,1]
  | _ => [3,1]

def gaps : ℕ → List ℕ
  | 0 => [3]
  | k+1 => (gaps k).flatMap expand

def a (n : ℕ) : ℕ := ((gaps n).take n).sum

theorem main : ∃ m : ℝ, (1.80 ≤ m ∧ m < 1.81) ∧
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 m) ∧
    ∀ n : ℕ, 1 ≤ n →
      (-2 < (a n : ℝ) / n - m ∧ (a n : ℝ) / n - m < 1 ↔ 2 ≤ n) := by sorry

end OMA.S_oeis_a286061_c2
