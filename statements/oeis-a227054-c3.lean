-- corrects: oeis-a227054-c2
import Mathlib

/-!
OEIS A227054, https://oeis.org/A227054.

The sequence `a(n)` (for `n ≥ 1`) is the least triangular number `t > 0` such
that `n * t` is a triangular number, or `0` if no such `t` exists.

The first edition `oeis-a227054` only checked the 20 listed zeros in the finite
range `1 ≤ n ≤ 729`. The second edition `oeis-a227054-c2` asserted that `a(n) = 0`
for `n ≥ 1` if and only if `n = m ^ 2` with `m ≥ 2` and `m = 2 ∨ m % 4 ≠ 2`,
which fails at square triangular numbers such as `35 ^ 2 = 1225 = T 49` and at
higher Chebyshev values such as `99 ^ 2` (where `99 ^ 2 * T 2 = T 242`).

This edition gives the complete characterization of all `n ≥ 1` with `a(n) = 0`:
every non-square `n ≥ 1` has `a(n) > 0`, and a square `n = m ^ 2` (`m ≥ 1`) has
`a(m ^ 2) = 0` if and only if `m ≥ 2` and `m` is not of the form `U_r(2 * k + 1)`
for any `k ≥ 1` and `r ≥ 1`, where `U_r` is the `r`-th Chebyshev polynomial of
the second kind (`Polynomial.Chebyshev.U ℤ`). It also records the exact match
with the 20 listed zeros in `1 ≤ n ≤ 729`.
-/

namespace OMA.S_oeis_a227054_c3

/-- The `k`-th triangular number `k * (k + 1) / 2`. -/
def T (k : ℕ) : ℕ := k * (k + 1) / 2

/-- The zero case of A227054: no positive triangular number `T k` (`k ≥ 1`) makes
`n * T k` a triangular number `T j`. -/
def IsZero (n : ℕ) : Prop := ¬ ∃ k j : ℕ, 1 ≤ k ∧ n * T k = T j

/-- The 20 listed indices of zeros in OEIS A227054 up to 729. -/
def L : Finset ℕ :=
  {4, 9, 16, 25, 49, 64, 81, 121, 144, 169, 225, 256, 289, 361, 400, 441, 529, 576, 625, 729}

theorem main :
    (∀ n : ℕ, 1 ≤ n →
      (IsZero n ↔
        ∃ m : ℕ, 2 ≤ m ∧ n = m ^ 2 ∧
          ¬ ∃ k r : ℕ, 1 ≤ k ∧ 1 ≤ r ∧
            (m : ℤ) = (Polynomial.Chebyshev.U ℤ (r : ℤ)).eval (2 * (k : ℤ) + 1))) ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ 729 → (IsZero n ↔ n ∈ L)) := by
  sorry

end OMA.S_oeis_a227054_c3
