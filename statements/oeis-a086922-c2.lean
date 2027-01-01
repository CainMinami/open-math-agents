-- corrects: oeis-a086922
import Mathlib

/-!
# A086922: idempotent (0,1) matrices, counted by number of ones

Source: https://oeis.org/A086922 (Number of idempotent n X n (0,1) matrices over the reals),
comment of Torlach Rush, Jun 18 2020.

The comment lets `m(n,k)` be the number of idempotent `n X n` (0,1) matrices with exactly `k`
entries equal to 1 and gives a table of `m(n,k)` for `k = 0, ..., 5`.

Correction. The rows `k = 4` and `k = 5` of the table are printed with `n` one too large:
* printed `m(n,4) = ((n - 3) (n - 2) (n - 1) (35 n - 124))/8`, which gives 0 at `n = 3`, while there
  are 12 such `3 X 3` matrices, for example the one with rows `110`, `000`, `110`;
* printed `m(n,5) = ((n - 4) (n - 3) (n - 2) (n - 1) (631 n - 2675))/120`, which gives 0 at `n = 4`,
  while there are 96 such `4 X 4` matrices.
With `n + 1` in place of `n` the two printed formulas give the true counts:
* `m(n,4) = (n - 2) (n - 1) n (35 n - 89) / 8`, values 0, 0, 12, 153, 645, 1815, ... for `n >= 1`;
* `m(n,5) = (n - 3) (n - 2) (n - 1) n (631 n - 2044) / 120`, values 0, 0, 0, 96, 1111, 5226, ...
The rows `k = 0, 1, 2, 3` are right as printed and are unchanged. The earlier edition
`oeis-a086922` states all six rows as printed.

Encoding, as in the earlier edition.
* A (0,1) matrix is given by a Boolean array `A : Fin n → Fin n → Bool`; `toMatrix A` is the
  real matrix with entry 1 where `A` is `true` and 0 elsewhere. Idempotent means
  `toMatrix A * toMatrix A = toMatrix A`, the product taken in `ℝ`.
* `ones A` is the number of entries 1, and `m n k` is the number of such idempotent matrices with
  `ones A = k`.
* A028895 is 5 times the triangular numbers, so `A028895(n - 1) = 5 (n - 1) n / 2`; A000292 are the
  tetrahedral numbers, so `A000292(n - 2) = (n - 2) (n - 1) n / 6`.
* All right-hand sides are evaluated in `ℚ`, so the divisions are exact.
-/

namespace OMA.S_oeis_a086922_c2

/-- The real `n X n` matrix with entries in `{0, 1}` described by the Boolean array `A`. -/
noncomputable def toMatrix {n : ℕ} (A : Fin n → Fin n → Bool) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if A i j then 1 else 0

/-- The number of entries of `A` equal to 1. -/
def ones {n : ℕ} (A : Fin n → Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n => A p.1 p.2 = true).card

/-- `m(n,k)`: the number of idempotent `n X n` (0,1) matrices over the reals with exactly `k`
entries equal to 1. -/
noncomputable def m (n k : ℕ) : ℕ :=
  Nat.card {A : Fin n → Fin n → Bool // ones A = k ∧ toMatrix A * toMatrix A = toMatrix A}

/-- Torlach Rush's table for `m(n,k)`, `k = 0, ..., 5`, for every `n >= 1`, with the index of the
last two rows corrected. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    (m n 0 : ℚ) = 1 ∧
    (m n 1 : ℚ) = n ∧
    (m n 2 : ℚ) = 5 * ((n : ℚ) - 1) * n / 2 ∧
    (m n 3 : ℚ) = 19 * (((n : ℚ) - 2) * ((n : ℚ) - 1) * n / 6) ∧
    (m n 4 : ℚ) = ((n : ℚ) - 2) * ((n : ℚ) - 1) * n * (35 * n - 89) / 8 ∧
    (m n 5 : ℚ) =
      ((n : ℚ) - 3) * ((n : ℚ) - 2) * ((n : ℚ) - 1) * n * (631 * n - 2044) / 120 := by
  sorry

end OMA.S_oeis_a086922_c2
