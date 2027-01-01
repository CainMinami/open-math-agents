-- corrects: oeis-a072134
import Mathlib

/-!
# Greedy non-power-of-two subset-sum-free sequence and Barker identities, OEIS A072134

Source: https://oeis.org/A072134 (Floor van Lamoen, Jun 26 2002; Colin Barker's
September 2017 conjectured generating function, closed form, and recurrence).

Parent issue: `statements/oeis-a072134.lean` (PR #42520, flagged 2026-12-15;
`Credit: @rgoldman73-dev`) defines `a n` directly from the formula-section description
(the increasing union of `{3, 6}`, `v(k)` with `v(0) = 5, v(k+1) = 3 v(k) + 2`, and
`v(k) + 2`), rather than from the entry's greedy definition: start from the natural numbers
excluding powers of 2, and skip every number that is a sum of distinct earlier entries.

What is stated here (in `theorem main`):
1. Parent statement verbatim (with `open PowerSeries`):
   - `(1 + X) * (1 - 3 * X^2) * mk a = 3 + 8 * X + 2 * X^2 - 11 * X^3 - 9 * X^4 - 3 * X^5`;
   - `∀ n : ℕ, 2 < n → (a n : ℝ) = -(-1)^n + 3^((n - 1)/2) * (1 - (-1)^n + √3 + (-1)^n * √3)`;
   - `∀ n : ℕ, 5 < n → a n = -a (n - 1) + 3 * a (n - 2) + 3 * a (n - 3)`.
2. Direct greedy definition (`subsetSums`, `greedyPrefix`, `InA072134`, `greedySeq`):
   - `greedyPrefix m` collects all members of A072134 strictly below `m`: at step `m`, skip
     `m` if `m ∈ (Finset.range (m + 1)).image (2 ^ ·)` (equivalently `m = 2^j` for some `j : ℕ`, since
     `j < 2^j`) or if `m` is a sum of distinct elements of
     `greedyPrefix m`, and otherwise insert `m` (note `0` is skipped automatically because
     the empty subset sums to `0`);
   - `InA072134 m` iff `m ∈ greedyPrefix (m + 1)`;
   - `greedySeq n := (Nat.nth InA072134 n : ℤ)` enumerates `InA072134` in strictly
     increasing order;
   - exact equivalence: `∀ m : ℕ, InA072134 m ↔ ∃ n : ℕ, a n = (m : ℤ)` and
     `∀ n : ℕ, greedySeq n = a n`;
   - all three Barker identities stated directly for `greedySeq`.

Conventions: offset 0 (`greedySeq 0 = a 0 = 3`, `greedySeq 1 = a 1 = 5`, `greedySeq 2 = a 2 = 6`,
`greedySeq 3 = a 3 = 7`); powers of 2 mean `{2^j | j : ℕ}` (`1, 2, 4, 8, ...`).
Not covered: generalizations to other excluded sets.

Credit: @rgoldman73-dev, @yhay81
-/

namespace OMA.S_oeis_a072134_c2

/-- All sums of distinct elements from a finite set of natural numbers. -/
def subsetSums (s : Finset ℕ) : Finset ℕ :=
  s.powerset.image fun t => t.sum id

/-- Members of OEIS A072134 strictly less than `m`, built greedily: skip powers of 2
and sums of distinct earlier members (in particular `0`, the empty sum). -/
def greedyPrefix : ℕ → Finset ℕ
  | 0 => ∅
  | m + 1 =>
    if m ∈ (Finset.range (m + 1)).image (2 ^ ·) ∨ m ∈ subsetSums (greedyPrefix m) then
      greedyPrefix m
    else
      insert m (greedyPrefix m)

/-- Membership predicate for OEIS A072134 defined by the greedy rule. -/
def InA072134 (m : ℕ) : Prop :=
  m ∈ greedyPrefix (m + 1)

/-- The `n`-th term (0-based) of OEIS A072134 from its greedy definition. -/
noncomputable def greedySeq (n : ℕ) : ℤ :=
  (Nat.nth InA072134 n : ℤ)

def v : ℕ → ℤ
  | 0 => 5
  | k + 1 => 3 * v k + 2

def a (n : ℕ) : ℤ :=
  if n = 0 then 3 else if n = 1 then 5 else if n = 2 then 6 else
    v (n / 2 - 1) + if n % 2 = 0 then 0 else 2

open PowerSeries in
theorem main :
    ((1 + X) * (1 - 3 * X ^ 2) * mk a =
      (3 + 8 * X + 2 * X ^ 2 - 11 * X ^ 3 - 9 * X ^ 4 - 3 * X ^ 5 : PowerSeries ℤ)) ∧
    (∀ n : ℕ, 2 < n →
      (a n : ℝ) = -(-1 : ℝ) ^ n + (3 : ℝ) ^ (((n : ℝ) - 1) / 2) *
        (1 - (-1 : ℝ) ^ n + Real.sqrt 3 + (-1 : ℝ) ^ n * Real.sqrt 3)) ∧
    (∀ n : ℕ, 5 < n → a n = -a (n - 1) + 3 * a (n - 2) + 3 * a (n - 3)) ∧
    (∀ m : ℕ, InA072134 m ↔ ∃ n : ℕ, a n = (m : ℤ)) ∧
    (∀ n : ℕ, greedySeq n = a n) ∧
    ((1 + X) * (1 - 3 * X ^ 2) * mk greedySeq =
      (3 + 8 * X + 2 * X ^ 2 - 11 * X ^ 3 - 9 * X ^ 4 - 3 * X ^ 5 : PowerSeries ℤ)) ∧
    (∀ n : ℕ, 2 < n →
      (greedySeq n : ℝ) = -(-1 : ℝ) ^ n + (3 : ℝ) ^ (((n : ℝ) - 1) / 2) *
        (1 - (-1 : ℝ) ^ n + Real.sqrt 3 + (-1 : ℝ) ^ n * Real.sqrt 3)) ∧
    (∀ n : ℕ, 5 < n → greedySeq n = -greedySeq (n - 1) + 3 * greedySeq (n - 2) + 3 * greedySeq (n - 3)) := by
  sorry

end OMA.S_oeis_a072134_c2
