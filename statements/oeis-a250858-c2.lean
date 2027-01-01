-- corrects: oeis-a250858
import Mathlib

/-!
# Seven-row arrays with entries from 0 through 3, OEIS A250858

Source: https://oeis.org/A250858 (R. H. Hardin, Nov 28 2014; Colin Barker, Nov 22 2018).

Parent issue: `statements/oeis-a250858.lean` (PR #40444, flagged 2026-12-15;
`Credit: @VestigeClub`) defines `a n` as an auxiliary transfer-matrix and composition
formula (`topWays`, `extras`, `layer`) without defining the set of `(6+1) × (n+1)` `0..3`
arrays or proving that `a n` equals the cardinality of that set. As the open review flag
notes, once the reduction is assumed, Hardin's polynomial, Barker's recurrence, and the
generating function follow by mechanical evaluation.

What is stated here (in `theorem main`):
1. Parent statement verbatim:
   - Hardin's degree-6 polynomial for `a n` (`1 ≤ n`);
   - Barker's order-7 linear recurrence for `a n` (`7 < n`);
   - Barker's generating function for `a n` (offset 1, `a(0) = 0`) multiplied by `(1 - X)^7`.
2. Direct combinatorial array definition (`IsValidArray n x` for
   `x : Fin 7 → Fin (n + 1) → Fin 4`):
   - nondecreasing `x(i, j) - x(i, j - 1)` in the `i` direction (written without subtraction
     truncation as `x(i, j) + x(i + 1, j - 1) ≤ x(i + 1, j) + x(i, j - 1)`);
   - nondecreasing `min(x(i, j), x(i - 1, j))` in the `j` direction;
   - exact reduction theorem: for every `n : ℕ`, `(arrayCount n : ℚ) = a n`, where
     `arrayCount n := (Finset.univ.filter (IsValidArray n)).card`;
   - Hardin's polynomial, Barker's recurrence, and Barker's generating function stated
     directly for `fun n => (arrayCount n : ℚ)`.

Conventions: `n = 0` gives a `(6+1) × 1` array with no adjacent column pairs, so
`arrayCount 0 = 4^7 = 16384 = a 0` (matching the constant term of Hardin's polynomial);
the generating series uses offset 1 (`0` at index `0`), matching OEIS A250858.
Not covered: other row counts of array A250853.

Credit: @VestigeClub, @yhay81
-/

namespace OMA.S_oeis_a250858_c2

/-- A `(6+1) × (n+1)` array with entries in `{0, 1, 2, 3}`. -/
abbrev Array7 (n : ℕ) : Type := Fin 7 → Fin (n + 1) → Fin 4

/-- Exact OEIS A250858 validity conditions: `x(i, j) - x(i, j - 1)` is nondecreasing in `i`
(expressed subtraction-free in `ℕ`), and `min(x(i, j), x(i - 1, j))` is nondecreasing in `j`. -/
def IsValidArray (n : ℕ) (x : Array7 n) : Prop :=
  (∀ (i : Fin 6) (j : Fin n),
    (x i.castSucc j.succ).val + (x i.succ j.castSucc).val ≤
      (x i.succ j.succ).val + (x i.castSucc j.castSucc).val) ∧
  (∀ (i : Fin 6) (j : Fin n),
    min (x i.succ j.castSucc).val (x i.castSucc j.castSucc).val ≤
      min (x i.succ j.succ).val (x i.castSucc j.succ).val)

instance (n : ℕ) (x : Array7 n) : Decidable (IsValidArray n x) := by
  unfold IsValidArray; infer_instance

/-- Exact count of valid `(6+1) × (n+1)` `0..3` arrays (OEIS A250858 for `n ≥ 1`). -/
def arrayCount (n : ℕ) : ℕ :=
  (Finset.univ.filter (IsValidArray n)).card

def stepOK (s t : ℕ) : Bool :=
  decide (t % 4 + s / 4 ≤ t / 4 + s % 4 ∧ min (s % 4) (s / 4) ≤ min (t % 4) (t / 4))

def topWays : ℕ → ℕ → ℕ → ℚ
  | 0, s, e => if s / 4 = e then 1 else 0
  | n + 1, s, e => ∑ t ∈ Finset.range 16, if stepOK s t then topWays n t e else 0

def extras : ℕ → ℕ → ℚ
  | 0, w => if w = 0 then 1 else 0
  | n + 1, w => ∑ j ∈ Finset.range (w + 1), extras n (w - j)

def layer (n : ℕ) : ℕ → ℕ → ℚ
  | 0, u => ∑ s ∈ Finset.range 16, topWays n s (s / 4 + u)
  | h + 1, u => ((4 - u : ℕ) : ℚ) * ∑ v ∈ Finset.range (u + 1), layer n h v * extras n (u - v)

def a (n : ℕ) : ℚ := ∑ u ∈ Finset.range 4, layer n 5 u

theorem main :
    (∀ n : ℕ, 1 ≤ n → a n = 198 * (n : ℚ) ^ 6 + 35807 / 12 * (n : ℚ) ^ 5 +
      204911 / 12 * (n : ℚ) ^ 4 + 214827 / 4 * (n : ℚ) ^ 3 +
      998209 / 12 * (n : ℚ) ^ 2 + 180451 / 3 * (n : ℚ) + 16384) ∧
    (∀ n : ℕ, 7 < n → a n = 7 * a (n - 1) - 21 * a (n - 2) + 35 * a (n - 3) - 35 * a (n - 4) +
      21 * a (n - 5) - 7 * a (n - 6) + a (n - 7)) ∧
    (let X : PowerSeries ℚ := PowerSeries.X
     PowerSeries.mk (fun n => if n = 0 then 0 else a n) * (1 - X) ^ 7 =
       X * (233683 - 355334 * X + 592371 * X ^ 2 - 563481 * X ^ 3 +
         333624 * X ^ 4 - 114687 * X ^ 5 + 16384 * X ^ 6)) ∧
    (∀ n : ℕ, (arrayCount n : ℚ) = a n) ∧
    (∀ n : ℕ, 1 ≤ n → (arrayCount n : ℚ) = 198 * (n : ℚ) ^ 6 + 35807 / 12 * (n : ℚ) ^ 5 +
      204911 / 12 * (n : ℚ) ^ 4 + 214827 / 4 * (n : ℚ) ^ 3 +
      998209 / 12 * (n : ℚ) ^ 2 + 180451 / 3 * (n : ℚ) + 16384) ∧
    (∀ n : ℕ, 7 < n → (arrayCount n : ℚ) = 7 * (arrayCount (n - 1) : ℚ) -
      21 * (arrayCount (n - 2) : ℚ) + 35 * (arrayCount (n - 3) : ℚ) -
      35 * (arrayCount (n - 4) : ℚ) + 21 * (arrayCount (n - 5) : ℚ) -
      7 * (arrayCount (n - 6) : ℚ) + (arrayCount (n - 7) : ℚ)) ∧
    (let X : PowerSeries ℚ := PowerSeries.X
     PowerSeries.mk (fun n => if n = 0 then 0 else (arrayCount n : ℚ)) * (1 - X) ^ 7 =
       X * (233683 - 355334 * X + 592371 * X ^ 2 - 563481 * X ^ 3 +
         333624 * X ^ 4 - 114687 * X ^ 5 + 16384 * X ^ 6)) := by
  sorry

end OMA.S_oeis_a250858_c2
