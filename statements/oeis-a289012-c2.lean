-- corrects: oeis-a289012
import Mathlib

/-!
OEIS A289012 and A289011, Clark Kimberling, OEIS Foundation (CC BY-SA 4.0).
https://oeis.org/A289012

False denotes zero. Each complete pair contributes at least three letters
on these words (there are no adjacent ones). Hence the common prefix
of successive iterates, initially 00, grows by at least one letter per
step. The first 2n letters of iterate 2n are therefore stable and contain
at least n zeros. Positions are one-based. The strict upper bound in the
entry needs two exceptions, since the word starts with 001.
-/

namespace OMA.S_oeis_a289012_c2
open Filter Topology

def step : List Bool → List Bool
  | false :: false :: l => false :: false :: true :: false :: step l
  | false :: true :: l => false :: false :: true :: step l
  | true :: false :: l => true :: false :: false :: step l
  | x :: l => x :: step l
  | [] => []

def iter : ℕ → List Bool
  | 0 => [false, false]
  | n + 1 => step (iter n)

def pos : List Bool → ℕ → ℕ
  | [], _ => 0
  | _, 0 => 0
  | false :: l, n + 1 => pos l n + 1
  | true :: l, n + 1 => pos l (n + 1) + 1

def a (n : ℕ) := pos (iter (2*n)) n

theorem main : Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 (Real.sqrt 2)) ∧
    a 1 = 1 ∧ a 2 = 2 ∧
    ∀ n : ℕ, 1 ≤ n → -1 < Real.sqrt 2 - (a n : ℝ) / n ∧
      (Real.sqrt 2 - (a n : ℝ) / n < -1 + Real.sqrt 2 ↔ 3 ≤ n) := by
  sorry

end OMA.S_oeis_a289012_c2
