-- corrects: oeis-a289009
import Mathlib

/-!
https://oeis.org/A289009 and https://oeis.org/A289007

Compute settled prefixes of the infinite word. The scan is left to right,
as in StringReplace. At 11 only the first bit is copied and consumed.
A final isolated bit awaits lookahead, so its output is left undecided.
Extending the input preserves all settled output. Since 00 grows to 0010,
these iterates are nested. Each processed pair contributes at least one
extra bit and the initial 0010 contains two such pairs, so lengths grow
without bound even allowing for the pending bit.

The graph of a lists every one in every settled prefix, with both rank
and position starting at one. The decimal prefix 1.75... means [1.75,1.76).
-/

namespace OMA.S_oeis_a289009_c2

def scan : List Bool → List Bool
  | false :: false :: t => false :: false :: true :: false :: scan t
  | false :: true :: t => false :: false :: true :: scan t
  | true :: false :: t => false :: true :: true :: scan t
  | true :: true :: t => true :: scan (true :: t)
  | _ => []

def word (i : ℕ) := scan^[i] [false, false]

def Positions (a : ℕ → ℕ) : Prop :=
  ∀ (i : ℕ) (p t : List Bool), word i = p ++ true :: t →
    a (p.count true + 1) = p.length + 1

theorem main : ∃ (a : ℕ → ℕ) (m : ℝ), Positions a ∧ 1.75 ≤ m ∧ m < 1.76 ∧
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / n) Filter.atTop (nhds m) ∧
    ∀ n : ℕ, 1 ≤ n → -2 < m - (a n : ℝ) / n ∧ m - (a n : ℝ) / n < 0 := by
  sorry

end OMA.S_oeis_a289009_c2
