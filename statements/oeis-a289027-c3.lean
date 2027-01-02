-- corrects: oeis-a289027-c2
import Mathlib

/-!
# OEIS A289027: Limit and bounds for the positions of 1 in A289025

Sources: https://oeis.org/A289027 and https://oeis.org/A289025.

OEIS A289025 is the infinite binary word obtained as the fixed point of the mapping
`00 -> 0010`, `01 -> 010`, `10 -> 001`, starting from `00`, computed by iterating
left-to-right non-overlapping replacement (`StringReplace`) on finite words.
OEIS A289027 is the 1-indexed sequence `a(n)` of positions of `1` in A289025
(`3, 7, 10, 14, 16, 20, ...`).

The conjecture in OEIS A289027 asks whether `a(n) / n -> 2 + sqrt 2` as `n -> ∞` and whether
`-1 < 2 + sqrt 2 - a(n) / n < -1 + sqrt 2` for all `n ≥ 1`.

This edition corrects `oeis-a289027-c2` in two respects:
1. `oeis-a289027-c2` omitted the substitution rule for A289025 and defined `a` directly by a
   recurrence without proving equivalence with A289025 / A289027. Here `step`, `iter`, the
   pointwise limit word `W` (A289025, 0-indexed), and `a` (A289027, 1-indexed positions of `1`
   in `W`) are formalized directly from the OEIS definitions, and `main` includes the
   convergence of `iter` to `W` and infinitude of `1`s in `W`.
2. `oeis-a289027-c2` weakened the upper bound from `<` to `≤` for `n ≥ 1` and restricted `<`
   to `n ≥ 2` without refuting the strict upper bound at `n = 1`. Here `main` resolves the
   conjecture in full: the limit `2 + sqrt 2` and the strict lower bound hold for all `n ≥ 1`,
   while the strict upper bound holds for `n ≥ 1` if and only if `n ≥ 2`, failing at `n = 1`
   with `a(1) = 3` and exact equality `2 + sqrt 2 - a(1) / 1 = -1 + sqrt 2`.

The accompanying proof reuses the recurrence-based bound and limit lemmas from
`oeis-a289027-c2` after establishing that the `step`/`iter`/`W`/`a` definition stabilizes and
satisfies that recurrence.
-/

namespace OMA.S_oeis_a289027_c3

open Filter Topology

/-- One pass of left-to-right non-overlapping replacement for the rules
`00 -> 0010`, `01 -> 010`, `10 -> 001` over a finite word; any unmatched letter
(such as `1` before `1`, or a final letter) is copied unchanged. -/
def step : List ℕ → List ℕ
  | 0 :: 0 :: l => 0 :: 0 :: 1 :: 0 :: step l
  | 0 :: 1 :: l => 0 :: 1 :: 0 :: step l
  | 1 :: 0 :: l => 0 :: 0 :: 1 :: step l
  | x :: l => x :: step l
  | [] => []

/-- The iterates of the A289025 replacement rule, starting from `00`. -/
def iter : ℕ → List ℕ
  | 0 => [0, 0]
  | n + 1 => step (iter n)

/-- A289025 (0-indexed): letter `i` is the eventual value of `(iter k)[i]?` if it stabilizes
to `some v`, and `0` otherwise. -/
noncomputable def W (i : ℕ) : ℕ := by
  classical
  exact if h : ∃ v K : ℕ, ∀ k : ℕ, K ≤ k → (iter k)[i]? = some v then Classical.choose h else 0

/-- A289027(n): the 1-indexed position of the `n`-th `1` in A289025 (`n ≥ 1`). -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.nth (fun i => W i = 1) (n - 1) + 1

/-- Full resolution of the OEIS A289027 conjecture:
1. Every coordinate of `iter k` eventually stabilizes to `W`, which contains infinitely many `1`s.
2. `a(n) / n → 2 + √2` as `n → ∞`.
3. `-1 < 2 + √2 - a(n) / n` for all `n ≥ 1`.
4. For `n ≥ 1`, `2 + √2 - a(n) / n < -1 + √2` holds if and only if `n ≥ 2`.
5. At `n = 1`, `a(1) = 3`, giving equality `2 + √2 - a(1) / 1 = -1 + √2`. -/
theorem main :
    (∀ i : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k → (iter k)[i]? = some (W i)) ∧
    Set.Infinite {i : ℕ | W i = 1} ∧
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 (2 + Real.sqrt 2)) ∧
    (∀ n : ℕ, 1 ≤ n → -1 < 2 + Real.sqrt 2 - (a n : ℝ) / n) ∧
    (∀ n : ℕ, 1 ≤ n → (2 + Real.sqrt 2 - (a n : ℝ) / n < -1 + Real.sqrt 2 ↔ 2 ≤ n)) ∧
    a 1 = 3 ∧
    2 + Real.sqrt 2 - (a 1 : ℝ) / 1 = -1 + Real.sqrt 2 := by
  sorry

end OMA.S_oeis_a289027_c3
