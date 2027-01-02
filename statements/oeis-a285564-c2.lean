-- corrects: oeis-a285564
import Mathlib

/-!
OEIS A285564, Clark Kimberling, https://oeis.org/A285564 (CC BY-SA 4.0).
Encode each 1 of A286939 by the number of zeros immediately preceding it.
The first gap is 2. In a run of k zeros followed by 1, the replacement
00 → 001, 1 → 000 produces floor(k/2) copies of 001 and then 3 + k%2
zeros. After the first emitted 1, the remaining copies give gaps 2,
and the first 1 of the next run has gap 5 + k%2. Thus the infinite
gap word G satisfies G = two :: expand G with the three rules below.
Each iteration fixes at least one further gap, so n rounds suffice.
The proposed lower bound fails at 1. We retain the limit conjecture
and specify exactly where the original two-sided bound holds.
-/
namespace OMA.S_oeis_a285564_c2
open Filter Topology

inductive Gap where
  | two | five | six

open Gap

def expand : List Gap → List Gap
  | [] => []
  | two :: l => five :: expand l
  | five :: l => two :: six :: expand l
  | six :: l => two :: two :: five :: expand l

def word : ℕ → List Gap
  | 0 => []
  | d+1 => two :: expand (word d)

def counts : List Gap → ℕ × ℕ × ℕ
  | [] => (0,0,0)
  | two :: l => let (x,y,z) := counts l; (x+1,y,z)
  | five :: l => let (x,y,z) := counts l; (x,y+1,z)
  | six :: l => let (x,y,z) := counts l; (x,y,z+1)

/-- One-based position of the n-th 1, including the n ones themselves. -/
def a (n : ℕ) : ℕ :=
  let (x,y,z) := counts ((word n).take n)
  3*x + 6*y + 7*z

theorem main : a 1 = 3 ∧ ∃ m : ℝ, (4.89 ≤ m ∧ m < 4.90) ∧
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 m) ∧
    ∀ n : ℕ, 1 ≤ n →
      (-1 < (a n : ℝ) / n - m ∧ (a n : ℝ) / n - m < 2 ↔ 2 ≤ n) := by sorry

end OMA.S_oeis_a285564_c2
