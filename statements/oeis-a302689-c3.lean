-- corrects: oeis-a302689-c2
import Mathlib

/-!
OEIS A302689 (https://oeis.org/A302689) and OEIS A258547 (https://oeis.org/A258547).

A302689 defines `a(n) = 4 + 2^n - 4*n` (offset 1) and lists the conjectured formula
`a(n) = A258547(n - 5)` for `n > 5`. A258547 (offset 1) is defined as the number of
`(n + 1) × (1 + 1)` arrays over `{0, 1}` such that in every `2 × 2` subblock, the
NE - SW antidiagonal difference is nondecreasing horizontally and the NW + SE diagonal
sum is nondecreasing vertically.

What was missing in `oeis-a302689-c2`:
1. `oeis-a302689-c2` did not formalize A258547 from the `(n + 1) × (1 + 1)` binary array
   definition with the two `2 × 2` subblock monotonicity conditions; instead, it built
   the reduction to two free corner entries and `n` diagonal pairs directly into the
   definition of `A258547`. Here `A258547` is defined directly as `hardin n 1`, counting
   all `(n + 1) × (1 + 1)` `0..1` arrays satisfying both `2 × 2` subblock conditions.
2. `oeis-a302689-c2` stated only the index-shifted identity `a(n) = A258547(n - 4)` for
   `n > 4` and did not address the literal printed relation `a(n) = A258547(n - 5)` for
   `n > 5`. Here `main` states both: the intended identity `a(n) = A258547(n - 4)` holds
   for every `n > 4`, while the literal printed relation `a(n) = A258547(n - 5)` fails
   for every `n > 5` (starting at `n = 6`, where `a(6) = 44` and `A258547(1) = 16`).

The counting recurrence for nondecreasing diagonal-weight sequences in the proof builds on
the recurrence structure from `oeis-a302689-c2`.
-/

namespace OMA.S_oeis_a302689_c3

/-- OEIS A302689: `a(n) = 4 + 2^n - 4*n` (offset 1). -/
def a (n : ℕ) : ℤ := 4 + (2 : ℤ) ^ n - 4 * (n : ℤ)

/-- The NE - SW antidiagonal difference of the `2 × 2` subblock with top-left corner `(i, j)`
in an `(n + 1) × (m + 1)` array over `{0, 1}`. -/
def antiDiagDiff {n m : ℕ} (x : Fin (n + 1) → Fin (m + 1) → Fin 2)
    (i : Fin n) (j : Fin m) : ℤ :=
  ((x i.castSucc j.succ).val : ℤ) - ((x i.succ j.castSucc).val : ℤ)

/-- The NW + SE diagonal sum of the `2 × 2` subblock with top-left corner `(i, j)`
in an `(n + 1) × (m + 1)` array over `{0, 1}`. -/
def diagSum {n m : ℕ} (x : Fin (n + 1) → Fin (m + 1) → Fin 2)
    (i : Fin n) (j : Fin m) : ℤ :=
  ((x i.castSucc j.castSucc).val : ℤ) + ((x i.succ j.succ).val : ℤ)

/-- The two `2 × 2` subblock monotonicity conditions of OEIS A258547 / A258554 on an
`(n + 1) × (m + 1)` array over `{0, 1}`: NE - SW antidiagonal difference nondecreasing
horizontally, and NW + SE diagonal sum nondecreasing vertically. -/
abbrev Good {n m : ℕ} (x : Fin (n + 1) → Fin (m + 1) → Fin 2) : Prop :=
  (∀ (i : Fin n) (j₁ j₂ : Fin m), j₁ ≤ j₂ → antiDiagDiff x i j₁ ≤ antiDiagDiff x i j₂) ∧
  (∀ (j : Fin m) (i₁ i₂ : Fin n), i₁ ≤ i₂ → diagSum x i₁ j ≤ diagSum x i₂ j)

/-- Number of `(n + 1) × (m + 1)` arrays over `{0, 1}` satisfying both monotonicity
conditions (OEIS A258554). -/
def hardin (n m : ℕ) : ℕ :=
  (Finset.univ.filter (fun x : Fin (n + 1) → Fin (m + 1) → Fin 2 => Good x)).card

/-- OEIS A258547(n) for `n ≥ 1`: number of `(n + 1) × (1 + 1)` arrays over `{0, 1}`
satisfying both `2 × 2` subblock monotonicity conditions. -/
def A258547 (n : ℕ) : ℕ := hardin n 1

/-- Complete resolution of the OEIS A302689 conjectured formula:
the index-corrected relation `a(n) = A258547(n - 4)` holds for every `n > 4`,
while the literal printed relation `a(n) = A258547(n - 5)` fails for every `n > 5`. -/
theorem main :
    (∀ n : ℕ, 4 < n → a n = (A258547 (n - 4) : ℤ)) ∧
    (∀ n : ℕ, 5 < n → a n ≠ (A258547 (n - 5) : ℤ)) := by
  sorry

end OMA.S_oeis_a302689_c3
