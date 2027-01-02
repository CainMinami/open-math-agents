-- corrects: oeis-a289017
import Mathlib

/-!
# Positions of 0 in the fixed point of a string replacement (OEIS A289017)

Source: OEIS A289017, name: "Positions of 0 in A289016; complement of A289018." Comments:
"Conjecture: a(n)/n -> 1.28..., and if m denotes this number, then -1 < m - a(n)/n < -1 + m for n >=
1." A289016 is the fixed point of the mapping 00->0010, 01->010, 10->000, starting with 00.

**What was wrong.** The earlier file asked for the strict bounds from n = 1 on, as printed. But a(1)
= 1 and a(2) = 2, so for n = 1 and n = 2 the upper bound is an equality, whatever m is. The accepted
disproof uses only n = 1. The conjecture about the limit was not touched.

**What changed.** The bounds are stated for n >= 3. This is a repair of the printed range, and it is
the largest range for which they can hold.

Notes.
* The open content is the limit: that a(n)/n converges, to a number that begins with 1.28. For n >=
  3 the upper bound only says a(n) > n.
* One pass of the mapping reads the word from left to right. Where 00, 01 or 10 starts, it is
  replaced and the reading goes on behind it. Any other letter (a 1 before a 1, or the last letter)
  is copied. This is the StringReplace of the program in the entry.
* The iterate i + 1 already agrees with the fixed point in the first i + 1 letters, so its letter
  with index i (counted from 0) is the letter of the fixed point. Checked for the first 20 iterates.
* A manuscript on all these mappings (Zenodo record 23407381, Section 9) proves many of the
  conjectures, but it leaves the limit for this mapping open.
* Checked by computer: the first 6000000 letters give a(n)/n = 1.2808 at the end, and the bounds
  hold there for all n >= 3.
-/

namespace OMA.S_oeis_a289017_c2

/-- One pass of the mapping `00 → 0010`, `01 → 010`, `10 → 000`. -/
def step : List ℕ → List ℕ
  | 0 :: 0 :: l => 0 :: 0 :: 1 :: 0 :: step l
  | 0 :: 1 :: l => 0 :: 1 :: 0 :: step l
  | 1 :: 0 :: l => 0 :: 0 :: 0 :: step l
  | x :: l => x :: step l
  | [] => []

/-- The letter with index `i` (from `0`) of the fixed point A289016: it is the letter with this
index in the iterate `i + 1` of the word `00`. -/
def w (i : ℕ) : ℕ := (step^[i + 1] [0, 0]).getD i 0

/-- A289017: the position, counted from `1`, of the `n`-th letter `0` of the fixed point. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun i => w i = 0) (n - 1) + 1

/-- **Conjecture (A289017).** `a(n)/n` tends to a number `m = 1.28...`, and
`-1 < m - a(n)/n < m - 1` for `n ≥ 3`. -/
theorem main :
    ∃ m : ℝ, 1.28 ≤ m ∧ m < 1.29 ∧
      Filter.Tendsto (fun n : ℕ => (a n : ℝ) / n) Filter.atTop (nhds m) ∧
        ∀ n : ℕ, 3 ≤ n → -1 < m - (a n : ℝ) / n ∧ m - (a n : ℝ) / n < m - 1 := by
  sorry

end OMA.S_oeis_a289017_c2
