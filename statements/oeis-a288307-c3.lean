-- corrects: oeis-a288307-c2
import Mathlib

/-!
# OEIS A288307: Positions of 0 in A288306

Sources: https://oeis.org/A288306 and https://oeis.org/A288307
(OEIS data licensed under CC BY-SA 4.0).

## Construction of A288306 and A288307
Starting from the binary word `00` (`false` represents `0`, `true` represents `1`), each pass
scans from left to right and replaces non-overlapping occurrences of `00` by `0010` and `1` by
`110`, copying any isolated `0` unchanged. Each iterate extends the previous iterate on the right,
so the iterates converge to the infinite binary word A288306. The sequence `a(n)` for `n ≥ 1`
(OEIS A288307) lists the 1-based positions of `0` in this limiting word, defined as the eventual
1-based position of the `n`-th `0` in the finite iterates.

## What this edition corrects over `oeis-a288307-c2`
OEIS A288307 conjectures `-1 < 2 - a(n)/n < 1` for every `n ≥ 1`, and the problem asks for a
complete verdict on `n ≥ 1`, including both small-`n` failures and whether the bound holds for all
larger `n`. The previous edition `oeis-a288307-c2` restricted the bound to `3 ≤ n` without
formally stating the failures at `n = 1` and `n = 2` (where `a(1) = 1` and `a(2) = 2` yield
`2 - a(n)/n = 1`, violating `< 1`) or proving that `-1 < 2 - a(n)/n ≤ 1` holds for every `n ≥ 1`.

This edition (`oeis-a288307-c3`) states the full answer for all `n ≥ 1`:
- `a(1) = 1` and `a(2) = 2`, explicitly witnessing equality `2 - a(n)/n = 1` at `n = 1, 2`;
- for every `n ≥ 1`, `-1 < 2 - a(n)/n ≤ 1`, and `2 - a(n)/n < 1 ↔ 3 ≤ n`.

The definitions `step`, `word`, `places`, and `isPosition` are reused from `oeis-a288307-c2`.
-/

namespace OMA.S_oeis_a288307_c3

open Filter

def step : List Bool → List Bool
  | false :: false :: xs => false :: false :: true :: false :: step xs
  | true :: xs => true :: true :: false :: step xs
  | b :: xs => b :: step xs
  | [] => []

def word : ℕ → List Bool
  | 0 => [false, false]
  | t + 1 => step (word t)

def places (b : Bool) : ℕ → List Bool → List ℕ
  | _, [] => []
  | p, c :: cs =>
    if c = b then p :: places b (p + 1) cs else places b (p + 1) cs

def isPosition (n p : ℕ) : Prop :=
  ∀ᶠ t : ℕ in atTop, (places false 1 (word t))[n - 1]? = some p

theorem main : ∃ a : ℕ → ℕ,
    (∀ n, 1 ≤ n → isPosition n (a n)) ∧
    a 1 = 1 ∧ a 2 = 2 ∧
    (∀ n : ℕ, 1 ≤ n →
      -1 < 2 - (a n : ℝ) / n ∧
      2 - (a n : ℝ) / n ≤ 1 ∧
      (2 - (a n : ℝ) / n < 1 ↔ 3 ≤ n)) := by
  sorry

end OMA.S_oeis_a288307_c3
