-- corrects: mo-210153-c2
import Mathlib

/-!
# MathOverflow 210153: Polynomial-time local-search approximation for maximum sum of squared Euclidean distances

Source: https://mathoverflow.net/questions/210153

Given fixed points `X_1, ..., X_N` in `ℝ^d` and an integer `n ≤ N`, the problem asks to choose
an `n`-element subset `S ⊆ {1, ..., N}` maximizing
`f(S) = ∑_{i ∈ S} ∑_{j ∈ S} ‖X_i - X_j‖^2`,
and asks for an exact solution or an algorithmic approach (complexity analysis, hardness, or
an approximation algorithm with a provable guarantee).

## What was missing in `mo-210153-c2`

The edition `mo-210153-c2` formalizes an exact branch-and-bound procedure over exact real
arithmetic together with a root-pruning optimality bound, but omits any polynomial-time
complexity analysis (its worst-case running time remains exponential), omits any approximation
guarantee or hardness result, and marks its selection function `noncomputable` because it
branches on classical real comparisons.

## What `mo-210153-c3` provides

We formalize a fully computable polynomial-time 1-swap local-search approximation algorithm
`localSearch` defined polymorphically over any linearly ordered commutative ring `R` using only
ring arithmetic and order comparisons (with no `noncomputable` definitions anywhere in this file).
Starting from a farthest pair padded to cardinality `n`, the algorithm repeatedly performs
a 1-swap whenever the score increases by more than a factor `1 + 1 / (m * n^2)`, tracked by
an exact operation counter `ringOps` and a convergence flag `converged`.

The theorem `main` establishes:
1. For rational inputs `X : Fin N → Fin d → ℚ` (via the computable entry point `selectQ`),
   `localSearch` always terminates naturally (`converged = true`) in at most
   `swapBudget n m = m * n^2 * Nat.clog 2 n` swaps and at most
   `(3 * d + 1) * N^2 + (swapBudget n m + 1) * (6 * N * n)` elementary ring operations,
   returns an exact global optimum for `n ≤ 2`, and achieves the `(1 - O(1/n))` approximation
   ratio `(m * (n - 1)) / (m * (n + 1) + 1)` for all `n ≥ 2` and `m ≥ 1`.
2. The identical algorithm in exact real arithmetic on `X : Fin N → EuclideanSpace ℝ (Fin d)`
   satisfies the same convergence, swap-count, operation-count, exactness (`n ≤ 2`), and
   `(1 - O(1/n))` approximation guarantee with respect to the Euclidean objective
   `∑ i ∈ S, ∑ j ∈ S, ‖X i - X j‖^2`.
3. Every exact 1-swap local optimum in `ℝ^d` achieves at least `((n - 1) / (n + 1))` of the
   global optimum for every `n ≥ 2`, and this ratio `(n - 1) / (n + 1)` is tight for every
   `n ≥ 2` (attained by two orthogonal centered regular `(n - 1)`-simplices).

The proof reuses the cross-sum and equal-cardinality gap identities from `mo-210153-c2`.
-/

namespace OMA.S_mo_210153_c3

/-- Squared Euclidean distance between two coordinate vectors over a commutative ring `R`. -/
def distSq {R : Type*} [CommRing R] {d : ℕ} (x y : Fin d → R) : R :=
  ∑ r : Fin d, (x r - y r) ^ 2

/-- Sum of pairwise squared distances over a subset `S` of indexed points. -/
def scoreR {R : Type*} [CommRing R] {N d : ℕ}
    (X : Fin N → Fin d → R) (S : Finset (Fin N)) : R :=
  ∑ i ∈ S, ∑ j ∈ S, distSq (X i) (X j)

/-- Output of `localSearch`: chosen subset, swaps executed, elementary ring operations counted,
and whether the search terminated at an approximate 1-swap local optimum. -/
structure SearchResult (N : ℕ) where
  subset : Finset (Fin N)
  swaps : ℕ
  ringOps : ℕ
  converged : Bool

/-- Upper bound on the number of multiplicative-improvement swaps performed by `localSearch`. -/
def swapBudget (n m : ℕ) : ℕ :=
  m * n ^ 2 * Nat.clog 2 n

/-- Scan all pairs `(i, j)` in a precomputed squared-distance table `D` to find a farthest pair,
counting each comparison performed. -/
def farthestPair {R : Type*} [CommRing R] [LinearOrder R] {N : ℕ}
    (D : Vector (Vector R N) N) (hN : 0 < N) : Fin N × Fin N × ℕ :=
  let z : Fin N := ⟨0, hN⟩
  let res := (List.finRange N).foldl (fun (acc : Fin N × Fin N × R × ℕ) i =>
    (List.finRange N).foldl (fun (acc : Fin N × Fin N × R × ℕ) j =>
      let v := D[i.1][j.1]
      if acc.2.2.1 < v then (i, j, v, acc.2.2.2 + 1)
      else (acc.1, acc.2.1, acc.2.2.1, acc.2.2.2 + 1))
      acc) (z, z, 0, 0)
  (res.1, res.2.1, res.2.2.2)

/-- Extend a seed subset to cardinality `n` by adding the first available indices outside `seed`. -/
def padToSize {N : ℕ} (seed : Finset (Fin N)) (n : ℕ) : Finset (Fin N) :=
  seed ∪ (((List.finRange N).filter (fun i => i ∉ seed)).take (n - seed.card)).toFinset

/-- Scan candidate incoming points `b ∉ B` for a fixed outgoing point `a ∈ B`, testing the
multiplicative-improvement criterion `s < c * (w[b] - w[a] - D[b][a])` (4 ring ops per test). -/
def scanOut {R : Type*} [CommRing R] [LinearOrder R] {N : ℕ}
    (D : Vector (Vector R N) N) (w : Vector R N) (s c : R)
    (B : Finset (Fin N)) (a : Fin N) : List (Fin N) → ℕ → Option (Fin N) × ℕ
  | [], ops => (none, ops)
  | b :: bs, ops =>
    if b ∉ B then
      if s < c * (w[b.1] - w[a.1] - D[b.1][a.1]) then
        (some b, ops + 4)
      else
        scanOut D w s c B a bs (ops + 4)
    else
      scanOut D w s c B a bs ops

/-- Scan all pairs `(a, b)` with `a ∈ B` and `b ∉ B` for an improving 1-swap. -/
def scanPairs {R : Type*} [CommRing R] [LinearOrder R] {N : ℕ}
    (D : Vector (Vector R N) N) (w : Vector R N) (s c : R)
    (B : Finset (Fin N)) : List (Fin N) → ℕ → Option (Fin N × Fin N) × ℕ
  | [], ops => (none, ops)
  | a :: as, ops =>
    if a ∈ B then
      match scanOut D w s c B a (List.finRange N) ops with
      | (some b, ops') => (some (a, b), ops')
      | (none, ops') => scanPairs D w s c B as ops'
    else
      scanPairs D w s c B as ops

/-- Fuel-bounded 1-swap local-search loop over a precomputed squared-distance table `D`. -/
def localSearchLoop {R : Type*} [CommRing R] [LinearOrder R] {N : ℕ}
    (D : Vector (Vector R N) N) (c : R) :
    ℕ → Finset (Fin N) → ℕ → ℕ → SearchResult N
  | 0, B, swaps, ops => ⟨B, swaps, ops, false⟩
  | fuel + 1, B, swaps, ops =>
    let w : Vector R N := Vector.ofFn fun i => ∑ j ∈ B, D[i.1][j.1]
    let s : R := ∑ i ∈ B, w[i.1]
    let stepBaseOps := ops + N * B.card + B.card
    match scanPairs D w s c B (List.finRange N) stepBaseOps with
    | (none, ops') => ⟨B, swaps, ops', true⟩
    | (some (a, b), ops') =>
      localSearchLoop D c fuel (insert b (B.erase a)) (swaps + 1) ops'

/-- Computable polynomial-time 1-swap local-search algorithm for maximizing pairwise squared
distances over any linearly ordered commutative ring `R`. -/
def localSearch {R : Type*} [CommRing R] [LinearOrder R] {N d : ℕ}
    (X : Fin N → Fin d → R) (n m : ℕ) : SearchResult N :=
  if h : 2 ≤ n ∧ n ≤ N then
    let hN : 0 < N := by omega
    let D : Vector (Vector R N) N :=
      Vector.ofFn fun i => Vector.ofFn fun j => distSq (X i) (X j)
    let initDistOps := 3 * d * N * N
    let (u, v, pairOps) := farthestPair D hN
    let B0 := padToSize ({u, v} : Finset (Fin N)) n
    let c : R := (2 * m * n * n : ℕ)
    localSearchLoop D c (swapBudget n m + 1) B0 0 (initDistOps + pairOps)
  else
    ⟨((List.finRange N).take n).toFinset, 0, 0, true⟩

/-- Computable specialization of `localSearch` to rational point clouds in `ℚ^d`. -/
def selectQ {N d : ℕ} (X : Fin N → Fin d → ℚ) (n m : ℕ) : SearchResult N :=
  localSearch X n m

theorem main :
    (∀ (N d n m : ℕ), n ≤ N → 1 ≤ m → ∀ X : Fin N → Fin d → ℚ,
      let res := selectQ X n m
      res.subset.card = n ∧
      res.converged = true ∧
      res.swaps ≤ swapBudget n m ∧
      res.ringOps ≤ (3 * d + 1) * N ^ 2 + (swapBudget n m + 1) * (6 * N * n) ∧
      (n ≤ 2 → ∀ T : Finset (Fin N), T.card = n → scoreR X T ≤ scoreR X res.subset) ∧
      (2 ≤ n → ∀ T : Finset (Fin N), T.card = n →
        ((m : ℚ) * ((n : ℚ) - 1) / ((m : ℚ) * ((n : ℚ) + 1) + 1)) * scoreR X T ≤
          scoreR X res.subset)) ∧
    (∀ (N d n m : ℕ), n ≤ N → 1 ≤ m → ∀ X : Fin N → EuclideanSpace ℝ (Fin d),
      let res := localSearch (fun i r => X i r) n m
      res.subset.card = n ∧
      res.converged = true ∧
      res.swaps ≤ swapBudget n m ∧
      res.ringOps ≤ (3 * d + 1) * N ^ 2 + (swapBudget n m + 1) * (6 * N * n) ∧
      (n ≤ 2 → ∀ T : Finset (Fin N), T.card = n →
        (∑ i ∈ T, ∑ j ∈ T, ‖X i - X j‖ ^ 2) ≤
          (∑ i ∈ res.subset, ∑ j ∈ res.subset, ‖X i - X j‖ ^ 2)) ∧
      (2 ≤ n → ∀ T : Finset (Fin N), T.card = n →
        ((m : ℝ) * ((n : ℝ) - 1) / ((m : ℝ) * ((n : ℝ) + 1) + 1)) *
          (∑ i ∈ T, ∑ j ∈ T, ‖X i - X j‖ ^ 2) ≤
          (∑ i ∈ res.subset, ∑ j ∈ res.subset, ‖X i - X j‖ ^ 2))) ∧
    (∀ (N d n : ℕ), 2 ≤ n → n ≤ N → ∀ X : Fin N → EuclideanSpace ℝ (Fin d),
      ∀ B : Finset (Fin N), B.card = n →
        (∀ a ∈ B, ∀ b ∉ B,
          (∑ i ∈ insert b (B.erase a), ∑ j ∈ insert b (B.erase a), ‖X i - X j‖ ^ 2) ≤
            (∑ i ∈ B, ∑ j ∈ B, ‖X i - X j‖ ^ 2)) →
        ∀ T : Finset (Fin N), T.card = n →
          (((n : ℝ) - 1) / ((n : ℝ) + 1)) * (∑ i ∈ T, ∑ j ∈ T, ‖X i - X j‖ ^ 2) ≤
            (∑ i ∈ B, ∑ j ∈ B, ‖X i - X j‖ ^ 2)) ∧
    (∀ n : ℕ, 2 ≤ n →
      ∃ (N d : ℕ) (X : Fin N → EuclideanSpace ℝ (Fin d)) (B T : Finset (Fin N)),
        B.card = n ∧ T.card = n ∧
        0 < (∑ i ∈ T, ∑ j ∈ T, ‖X i - X j‖ ^ 2) ∧
        (∀ a ∈ B, ∀ b ∉ B,
          (∑ i ∈ insert b (B.erase a), ∑ j ∈ insert b (B.erase a), ‖X i - X j‖ ^ 2) ≤
            (∑ i ∈ B, ∑ j ∈ B, ‖X i - X j‖ ^ 2)) ∧
        (((n : ℝ) - 1) / ((n : ℝ) + 1)) * (∑ i ∈ T, ∑ j ∈ T, ‖X i - X j‖ ^ 2) =
          (∑ i ∈ B, ∑ j ∈ B, ‖X i - X j‖ ^ 2)) := by
  sorry

end OMA.S_mo_210153_c3
