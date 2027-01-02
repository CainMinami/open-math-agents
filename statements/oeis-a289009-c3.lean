-- corrects: oeis-a289009-c2
import Mathlib

/-!
Source: https://oeis.org/A289009 and https://oeis.org/A289007

OEIS A289007 is the infinite binary fixed-point word obtained by iterating the
left-to-right string-rewriting mapping `00 -> 0010`, `01 -> 001`, `10 -> 011`
(leaving an unmatched leading `1` in `11` and any single trailing character
unchanged, as in Mathematica's `StringReplace`), starting from `00`. OEIS A289009
is the sequence `a(1) < a(2) < ...` of 1-indexed positions of `1` in A289007.

The question asks whether the limit `m = lim_{n -> infty} a(n) / n` exists and
satisfies `-2 < m - a(n) / n < 0` for every `n >= 1`.

How this edition corrects `oeis-a289009-c2`:
1. `oeis-a289009-c2` added the requirement `1.75 <= m` and `m < 1.76`, whereas
   the source treats `1.75...` only as a conjectural decimal value (explicitly
   noting that it may be slightly wrong and that correcting the decimal alone
   does not settle the problem). This edition removes that extra bound on `m`.
2. The full left-to-right rewriting step for A289007 is formalized directly,
   defining the infinite word `w : ℕ → Bool` as the pointwise limit of its
   iterates from `00`, and `a : ℕ → ℕ` (on `n ≥ 1`) as the strictly increasing
   enumeration of the 1-indexed positions of `1` in `w`.
3. Quantifying universally over `w` and `a` satisfying these specifications
   prevents any vacuous refutation from a non-existent limit word or finitely
   many ones.
-/

namespace OMA.S_oeis_a289009_c3

/-- One iteration of the left-to-right string-rewriting mapping of OEIS A289007:
`00 -> 0010`, `01 -> 001`, `10 -> 011`, leaving an unmatched leading `1` in `11`
and any single trailing bit unchanged. -/
def rewrite : List Bool → List Bool
  | false :: false :: t => false :: false :: true :: false :: rewrite t
  | false :: true :: t => false :: false :: true :: rewrite t
  | true :: false :: t => false :: true :: true :: rewrite t
  | true :: true :: t => true :: rewrite (true :: t)
  | [b] => [b]
  | [] => []

/-- The `k`-th iterate of `rewrite` starting from `00`. -/
def iterate (k : ℕ) : List Bool := rewrite^[k] [false, false]

/-- `w` (0-indexed) is the infinite fixed-point word A289007: every position `j`
stabilizes to `w j` in `iterate k` for all sufficiently large `k`. -/
def IsLimitWord (w : ℕ → Bool) : Prop :=
  ∀ j : ℕ, ∃ K : ℕ, ∀ k ≥ K, (iterate k)[j]? = some (w j)

/-- `a` (on `n ≥ 1`) enumerates in strictly increasing order all 1-indexed
positions of `true` (`1`) in `w`. -/
def IsOnePositions (w : ℕ → Bool) (a : ℕ → ℕ) : Prop :=
  (∀ n : ℕ, 1 ≤ n → 1 ≤ a n) ∧
  (∀ n : ℕ, 1 ≤ n → a n < a (n + 1)) ∧
  (∀ j : ℕ, w j = true ↔ ∃ n : ℕ, 1 ≤ n ∧ a n = j + 1)

theorem main : ∀ (w : ℕ → Bool) (a : ℕ → ℕ),
    IsLimitWord w → IsOnePositions w a →
    ∃ m : ℝ,
      Filter.Tendsto (fun n : ℕ => (a n : ℝ) / n) Filter.atTop (nhds m) ∧
      ∀ n : ℕ, 1 ≤ n → -2 < m - (a n : ℝ) / n ∧ m - (a n : ℝ) / n < 0 := by
  sorry

end OMA.S_oeis_a289009_c3
