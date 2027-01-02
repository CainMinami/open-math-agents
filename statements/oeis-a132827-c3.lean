-- corrects: oeis-a132827-c2
import Mathlib

/-!
# OEIS A132827: insertion-point array of A132828 equals the dispersion of `⌊n*φ + n + 1⌋`

Sources:
- https://oeis.org/A132827
- https://oeis.org/A132828
- https://oeis.org/A133117
- https://oeis.org/A005614

## Mathematical background

OEIS A132827 is defined as the rectangular array obtained by placing each positive integer `n` into
a column determined by its insertion point when building the permutation OEIS A132828 from the
infinite Fibonacci word OEIS A005614 (starting from `1` and iterating `0 ↦ 1`, `1 ↦ 10`), omitting
empty columns:

1. Truncating the first `n - 1` bits of the infinite Fibonacci word `fibWord` (A005614) gives an
   infinite binary suffix whose dyadic real value is
   `truncVal n = ∑' k, fibWord (n - 1 + k) / 2^(k + 1)`.
2. Starting from the empty list `P(0) = []`, each positive integer `n = 1, 2, ...` is inserted into
   `P(n - 1)` at the 1-based insertion point `insPoint n = inf {i ≥ 1 | truncVal n ≤ truncVal i}`
   (equivalently, the first `i < n` with `truncVal n ≤ truncVal i`, or `n` if none exists; see
   A132828 and A133117). For `N = 255`, `P(255)` reproduces OEIS A132828.
3. Collecting all non-empty insertion points in increasing order `colPos 0 < colPos 1 < ...`
   (omitting empty columns) and listing in column `j` the positive integers `n` with
   `insPoint n = colPos j` in increasing order yields the insertion-point array `M i j` (A132827).

The open conjecture in A132827 asserts that this insertion-point array `M` equals the dispersion
`T` of `f(n) = ⌊n * φ + n + 1⌋₊ = ⌊n * φ^2⌋₊ + 1` (where `φ = (1 + √5) / 2` is the golden ratio):
row `i` begins with the `i`-th positive integer not in `{f(n) | n ≥ 1}`, and each entry is followed
in its row by its image under `f`.

## What was missing in `oeis-a132827-c2`

The earlier edition `oeis-a132827-c2` only defined the corrected closed-form array
`A(i, j) = (b(i) + 1) * F(2j) + (i - b(i)) * F(2j + 1)` (with `b(i) = i - ⌊i / φ⌋₊`) and proved
that `A` equals the dispersion `T` of `f`, without formalizing the infinite Fibonacci word A005614,
the insertion process generating A132828, or the insertion-point array `M` itself.

This edition formalizes the substitution-defined Fibonacci word `fibWord`, the dyadic suffix values
`truncVal`, the insertion points `insPoint`, the permutations `perm` (A132828), and the
insertion-point array `M` (A132827), and asserts:

1. `M` equals the dispersion `T` of `f` at every `(i, j)`.
2. Reading `M` by antidiagonals gives `T` at the standard antidiagonal index and reproduces all 36
   listed terms of OEIS A132827.
3. `M i j = A i (j + 1)` for all `i, j`, connecting the insertion-point array to the closed form
   studied in `oeis-a132827-c2`.
4. The `j`-th non-empty insertion point is `colPos j = F(2(j + 1))`, every `n ≤ N` has exactly
   `insPoint n - 1` smaller elements to its left in `perm N`, and in particular every entry `M i j`
   in column `j` has `F(2(j + 1)) - 1` smaller elements to its left in `perm N` for all `N ≥ M i j`.
5. Each positive integer has a unique position in `M`.
6. The permutation `perm` matches the small example `perm 8` (A133117) and all 51 displayed terms
   of OEIS A132828 (`perm 255`).

The proof reuses the Beatty/dispersion lemmas for `A` and `T` from `oeis-a132827-c2`.
-/

namespace OMA.S_oeis_a132827_c3

/-- One step of the Fibonacci morphism `0 ↦ 1`, `1 ↦ 10` defining OEIS A005614. -/
def fibStep (w : List ℕ) : List ℕ :=
  w.flatMap fun d => if d = 0 then [1] else [1, 0]

/-- The `k`-th iterate of `fibStep` starting from `[1]`. -/
def fibIter : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => fibStep (fibIter k)

/-- The infinite Fibonacci word OEIS A005614 (0-indexed): `fibWord n` is the `n`-th bit,
extracted from `fibIter (n + 1)` (whose length is `F(n + 3) > n`). -/
def fibWord (n : ℕ) : ℕ :=
  (fibIter (n + 1)).getD n 0

/-- The dyadic real value of the infinite Fibonacci word A005614 after truncating the first
`n - 1` terms (`n ≥ 1`): `∑' k, fibWord (n - 1 + k) / 2^(k + 1)`. -/
noncomputable def truncVal (n : ℕ) : ℝ :=
  ∑' k : ℕ, (fibWord (n - 1 + k) : ℝ) / (2 : ℝ) ^ (k + 1)

/-- The 1-based insertion point of `n ≥ 1` into `P(n - 1)` when building A132828:
the least positive integer `i` with `truncVal n ≤ truncVal i`. -/
noncomputable def insPoint (n : ℕ) : ℕ :=
  sInf {i : ℕ | 0 < i ∧ truncVal n ≤ truncVal i}

/-- Insert `x` at 0-based index `idx` into `l`. -/
def listInsertAt (l : List ℕ) (idx x : ℕ) : List ℕ :=
  l.take idx ++ [x] ++ l.drop idx

/-- The permutation `P(N)` of `{1, ..., N}` built by successively inserting `n = 1, ..., N`
at 1-based position `insPoint n` (0-based index `insPoint n - 1`). For `N = 255` this is A132828. -/
noncomputable def perm : ℕ → List ℕ
  | 0 => []
  | n + 1 => listInsertAt (perm n) (insPoint (n + 1) - 1) (n + 1)

/-- Number of entries `< n` appearing to the left of `n` in `l`. -/
def countSmallerLeft (l : List ℕ) (n : ℕ) : ℕ :=
  ((l.takeWhile (· ≠ n)).filter (· < n)).length

/-- The `j`-th non-empty insertion point (0-indexed column `j`), omitting empty columns. -/
noncomputable def colPos (j : ℕ) : ℕ :=
  Nat.nth (fun c => ∃ n : ℕ, 0 < n ∧ insPoint n = c) j

/-- The insertion-point array `M(i, j)` (OEIS A132827, 0-indexed row `i`, 0-indexed column `j`):
the `i`-th positive integer (in increasing order) whose insertion point is `colPos j`. -/
noncomputable def M (i j : ℕ) : ℕ :=
  Nat.nth (fun n => 0 < n ∧ insPoint n = colPos j) i

/-- The insertion-point array `M` read by antidiagonals, offset 0. -/
noncomputable def mAnti (n : ℕ) : ℕ :=
  let d := (Nat.sqrt (8 * n + 1) - 1) / 2
  let k := n - d * (d + 1) / 2
  M k (d - k)

/-- `f(n) = ⌊n * φ + n + 1⌋₊`, where `φ = (1 + √5) / 2` is the golden ratio. -/
noncomputable def f (n : ℕ) : ℕ :=
  ⌊(n : ℝ) * ((1 + Real.sqrt 5) / 2) + n + 1⌋₊

/-- Start of row `i` (0-indexed) of the dispersion of `f`: the `i`-th positive integer
not of the form `f(n)`, `n ≥ 1`. -/
noncomputable def start (i : ℕ) : ℕ :=
  Nat.nth (fun m => 0 < m ∧ ¬ ∃ n, 0 < n ∧ f n = m) i

/-- Entry of the dispersion of `f` in row `i`, column `j` (both 0-indexed). -/
noncomputable def T (i j : ℕ) : ℕ :=
  f^[j] (start i)

/-- `b(i) = i - ⌊i / φ⌋₊`, where `φ` is the golden ratio. -/
noncomputable def b (i : ℕ) : ℕ :=
  i - ⌊(i : ℝ) / ((1 + Real.sqrt 5) / 2)⌋₊

/-- Closed-form table `A(i, j) = (b(i) + 1) * F(2j) + (i - b(i)) * F(2j + 1)`, `i ≥ 0`, `j ≥ 1`. -/
noncomputable def A (i j : ℕ) : ℕ :=
  (b i + 1) * Nat.fib (2 * j) + (i - b i) * Nat.fib (2 * j + 1)

theorem main :
    (∀ i j : ℕ, M i j = T i j) ∧
    ((List.range 36).map mAnti =
      [1, 3, 2, 8, 6, 4, 21, 16, 11, 5, 55, 42, 29, 14, 7, 144, 110, 76, 37, 19, 9,
        377, 288, 199, 97, 50, 24, 10, 987, 754, 521, 254, 131, 63, 27, 12]) ∧
    (∀ i j : ℕ, mAnti ((i + j) * (i + j + 1) / 2 + i) = T i j) ∧
    (∀ i j : ℕ, M i j = A i (j + 1)) ∧
    (∀ j : ℕ, colPos j = Nat.fib (2 * (j + 1))) ∧
    (∀ N n : ℕ, 0 < n → n ≤ N → countSmallerLeft (perm N) n = insPoint n - 1) ∧
    (∀ i j N : ℕ, M i j ≤ N → countSmallerLeft (perm N) (M i j) = Nat.fib (2 * (j + 1)) - 1) ∧
    (∀ m : ℕ, 0 < m → ∃! p : ℕ × ℕ, M p.1 p.2 = m) ∧
    (perm 8 = [7, 5, 4, 6, 2, 1, 3, 8]) ∧
    ((perm 255).take 51 =
      [255, 253, 251, 250, 252, 248, 246, 245, 247, 243, 242, 244, 249, 240, 238, 237, 239,
        235, 233, 232, 234, 230, 229, 231, 236, 227, 225, 224, 226, 222, 221, 223, 228, 241,
        219, 217, 216, 218, 214, 212, 211, 213, 209, 208, 210, 215, 206, 204, 203, 205, 201]) := by
  sorry

end OMA.S_oeis_a132827_c3
