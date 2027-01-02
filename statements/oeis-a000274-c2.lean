-- corrects: oeis-a000274
import Mathlib

/-!
# OEIS A000274: permutations with exactly two successions

Source: https://oeis.org/A000274 and https://oeis.org/A000274/a000274.pdf
Credit: @justusklocke-cloud (the parent statement `oeis-a000274`, whose theorem is kept below)

A000274: "Number of permutations of length n with 2 consecutive ascending pairs" (offset 1:
0, 0, 1, 3, 18, 110, 795, ...). A consecutive ascending pair (a succession) of a permutation
written as a word `w_1 ... w_n` is a position `i` with `w_(i+1) = w_i + 1`. The parent takes the
value from the derangement formula of the entry's Mathematica program,
`a(n) = (n-1) * D(n-1) / 2`, and states Mathar's floor formula
`a(n) = ([n!/e] - [(n-1)!/e]) / 2` for `n >= 2`, proved by Sela Fried (Corollary 3 of
*On sequence A000274 in the OEIS*).

Scope: the parent never defines the permutations or the successions, so its `a` is only the
formula. The second conjunct of `main` supplies the clause of the name: for every `n`, the number
of permutations of `1, ..., n` with exactly two successions is `a n`.

Conventions. A permutation of length `n` is a list of naturals that is a rearrangement of
`[1, 2, ..., n]` (`List.range' 1 n`); `succs` counts its successions. For `n = 0` the only
permutation is the empty word, with no successions, and `a 0 = 0` (the parent's `a` at `0`,
where `n - 1` truncates to `0`); the entry itself starts at `n = 1`.

Earlier work: the proof of the first conjunct follows the parent proof of the floor formula
(upstream `proofs/oeis-a000274.lean`). The count of permutations with `k` successions,
`choose (n-1) k * A000255 (n-1-k)`, is classical (Roselle 1968).
-/

namespace OMA.S_oeis_a000274_c2

/-- The one-based value of A000274 from its derangement formula, as in the parent. -/
def a (n : ℕ) : ℚ :=
  ((n - 1 : ℕ) : ℚ) * (numDerangements (n - 1) : ℚ) / 2

/-- The number of successions of a word: adjacent entries `x, y` with `y = x + 1`. -/
def succs : List ℕ → ℕ
  | x :: y :: t => (if y = x + 1 then 1 else 0) + succs (y :: t)
  | _ => 0

/-- Permutations of `1, ..., n` with exactly two successions. -/
def twoSucc (n : ℕ) : Set (List ℕ) :=
  {l | l.Perm (List.range' 1 n) ∧ succs l = 2}

theorem main :
    (∀ n : ℕ, 2 ≤ n →
      a n =
        ((Int.floor ((n.factorial : ℝ) / Real.exp 1) -
          Int.floor (((n - 1).factorial : ℝ) / Real.exp 1) : ℤ) : ℚ) / 2) ∧
    ∀ n : ℕ, ((twoSucc n).ncard : ℚ) = a n := by
  sorry

end OMA.S_oeis_a000274_c2
