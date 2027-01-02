-- corrects: oeis-a054116
import Mathlib

/-!
# A054116: Diagonal of A054115 and Mathar's recurrence

Source: https://oeis.org/A054116 and https://oeis.org/A054115
Credit: @yhay81 (corrected edition).

The parent statement `oeis-a054116` defined `a(n)` directly by Robert G. Wilson's factorial-sum
formula `∑_{k=2}^{n} k!` rather than from the OEIS name `a(n) = T(n, n - 1)` where `T` is the
row-sum-generated triangular array A054115, reducing R. J. Mathar's recurrence (Jun 13 2013) to
a 6-line `Finset.sum_Icc_succ_top; ring` identity.

This corrected edition defines the triangular array `T(n, k)` (A054115) directly from its row
sums `r(h) = ∑_{j=0}^{h} T(h, j)` with `T(n, 0) = 1`, `T(n, 1) = r(n - 1)`, and
`T(n, k) = T(n, k - 1) + r(n - k)` for `2 ≤ k ≤ n` (with row 0 equal to `[1]`, so `r(0) = 1`),
defines `a(n) = T(n, n - 1)` for `n ≥ 1`, and states:
1. Wilson's formula: `a(n) = ∑_{k=2}^{n} k!` for `n ≥ 2` (and `a(1) = 1`);
2. Mathar's recurrence: `a(n) - (n + 1) * a(n - 1) + n * a(n - 2) = 0` for `n ≥ 4`.

Not covered: John M. Campbell's determinant formula and Sergei N. Gladkovskii's continued
fraction generating function.
-/

namespace OMA.S_oeis_a054116_c2

/-- Row sums `r h` of the A054115 triangle. -/
def rowSum : ℕ → ℕ
  | 0 => 1
  | n + 1 =>
    1 + ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (k + 1), rowSum (n - j)

/-- The A054115 triangular array `T(n, k)` for `0 ≤ k ≤ n`. -/
def T (n k : ℕ) : ℕ :=
  if k = 0 then 1 else ∑ j ∈ Finset.Icc 1 k, rowSum (n - j)

/-- A054116 (offset 1): `a(n) = T(n, n - 1)`. -/
def a (n : ℕ) : ℤ := (T n (n - 1) : ℤ)

theorem main :
    (a 1 = 1 ∧ ∀ n : ℕ, 2 ≤ n → a n = ∑ k ∈ Finset.Icc 2 n, (k.factorial : ℤ)) ∧
    (∀ n : ℕ, 4 ≤ n → a n - ((n : ℤ) + 1) * a (n - 1) + (n : ℤ) * a (n - 2) = 0) := by
  sorry

end OMA.S_oeis_a054116_c2
