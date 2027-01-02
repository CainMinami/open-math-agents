-- corrects: oeis-a341757-c2
import Mathlib

/-!
# OEIS A341757: inequality for indices of records in A341755

Source: https://oeis.org/A341757 and https://oeis.org/A341755.

## What was wrong in earlier editions

The problem asks whether `|a(3n + 3) / 10 - a(3n)| ≤ 1` holds for all `n ≥ 1`, where
`a(1) < a(2) < ...` are the indices `n ≥ 0` at which `A341755(n)` attains a strict record value.

- The initial statement (`oeis-a341757`) conjoined this inequality with two closed-form formulas
  from the OEIS formula section (`a(3n + 1) = 94...4` and `a(3n + 3) = 48...86`), making the
  conjunction internally inconsistent without using the definition of `a`.
- The previous edition (`oeis-a341757-c2`) omitted the asked inequality altogether and stated only
  those two strictly stronger closed-form formulas instead.

## What changed

This edition states the asked inequality `|a(3n + 3) / 10 - a(3n)| ≤ 1` for all `n ≥ 1` on its
own. The definitions of `good`, `chain`, `IsRecord`, and `a` follow `oeis-a341757-c2`, with the
decimal digits of `0` given explicitly as `[0]` (which leaves `good` unchanged for every `k : ℕ`,
since `0 + 1 = 1` already shares the digit `1` with `1`).

## Well-definedness notes

- For every `n : ℕ`, the set `{j : ℕ | ¬ good (n + j)}` is nonempty: for `r` large enough that
  `k = (10 ^ r - 1) / 3 ≥ n`, the numbers `k` and `k + 1` use only digits in `{3, 4}` while
  `2 * k + 1` uses only digits in `{6, 7}`, so `¬ good k`. Hence `sInf` never evaluates on `∅`.
- The sequence `chain` is unbounded above (at powers of `10`, arbitrarily long chains share the
  digit `0`), so `{n : ℕ | IsRecord n}` is infinite and `Nat.nth IsRecord (n - 1)` is well-defined
  for every `n ≥ 1`.
-/

namespace OMA.S_oeis_a341757_c3

/-- Decimal digits of `n`, with `0` represented by `[0]`. -/
def decDigits (n : ℕ) : List ℕ :=
  if n = 0 then [0] else Nat.digits 10 n

/-- The consecutive pair `(k, k + 1)` shares a decimal digit with its sum `2 * k + 1`. -/
def good (k : ℕ) : Prop :=
  ∃ d, (d ∈ decDigits k ∨ d ∈ decDigits (k + 1)) ∧ d ∈ decDigits (2 * k + 1)

open Classical in
/-- OEIS A341755 (offset 0): the length of the longest chain of consecutive integers starting at
`n` such that every consecutive pair `(k, k + 1)` in the chain shares a decimal digit with
`2 * k + 1`, or `0` if the first pair `(n, n + 1)` fails. -/
noncomputable def chain (n : ℕ) : ℕ :=
  if sInf {j : ℕ | ¬ good (n + j)} = 0 then 0 else sInf {j : ℕ | ¬ good (n + j)} + 1

/-- `n` is a strict record index of `chain` (OEIS A341755). -/
def IsRecord (n : ℕ) : Prop := ∀ m < n, chain m < chain n

/-- OEIS A341757 (offset 1): the `n`-th strict record index of `chain`, with `a 1 = 0`. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth IsRecord (n - 1)

/-- Whether `|a(3n + 3) / 10 - a(3n)| ≤ 1` holds for all `n ≥ 1`. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n →
      |(a (3 * n + 3) : ℝ) / 10 - (a (3 * n) : ℝ)| ≤ 1 := by
  sorry

end OMA.S_oeis_a341757_c3
