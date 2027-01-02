-- corrects: oeis-a205494
import Mathlib

/-!
# OEIS A205494: both conjectures (row 4 equals column 4 of A205497, and the ratio limit)

Source: https://oeis.org/A205494 (and https://oeis.org/A205497)
Credit: @pankajarm

The entry A205494 (read on 2027-01-01 from the oeisdata repository) says:

  Name: Conjectured row or column n=4 of array A205497.
  CONJECTURE 1. a(n) = M_{n,4} = M_{4,n}, where M = A205497.
  CONJECTURE 2. Let w=2*cos(Pi/11). Then lim_{n->oo} a(n+1)/a(n) = w^4-3*w^2+1 = spectral radius of
  the 5 X 5 unit-primitive matrix (see [Jeffery]) A_{11,4} = [0,0,0,0,1; 0,0,0,1,1; 0,0,1,1,1;
  0,1,1,1,1; 1,1,1,1,1].
  (L. Edson Jeffery, Jan 28 2012; offset 0; data 1, 26, 334, 2951, 20641, 123216, ...; the entry
  also gives a rational generating function.)

The entry A205497 says:

  Triangle read by rows: Zig-zag Eulerian number triangle T(n, k).
  T(n, k) is the number of up-down permutations of length n with k "big returns". A big return is
  a pair (i, i+1) for which i appears more than one place to the right of i+1 in the permutation.
  (Kyle Petersen, Jun 02 2024; rows 0, 1, 2 are 1, and row n >= 2 is T(n, 0), ..., T(n, n-2).)
  Omitting the first two ones, a rectangular array M read by antidiagonals in which entry
  M_{n-k, k} in row n-k and column k, 0 <= k <= n, gives the coefficient of x^k ...
  let M_{n, k} denote the entry in row n and column k of M, n, k in {0, 1, ...}.

Indexing. After the first two ones of A205497, antidiagonal `d` of `M` is row `d + 2` of the
triangle, so `M_{r,c} = T(r + c + 2, c)`; this is `M r c` below. Column 4 of `M` is
`M_{n,4} = T(n + 6, 4)` (1, 26, 334, 2951, ...) and row 4 is `M_{4,n} = T(n + 6, n)`; both agree
with the data of A205494 (checked by brute force over permutations for n <= 3). As for A205493 in the
edition oeis-a205493, `a n` is taken to be the column `T (n + 6) 4` named by the entry, so the first
equality of Conjecture 1 holds by definition and its content here is `M_{n,4} = M_{4,n}`. That the
entry's own terms and generating function are those of this column is chalu72's Lean result (see
Earlier work); it is not claimed here.

Earlier edition. The edition oeis-a205494 (statement and proof by @max-otc, pull requests 55411
and 55424 of lefttosolve2/open-math-agents, merged 2026-11-29) defines `a n` as the n-th listed term
and states only that the list of the first 21 terms equals itself; issues 101773 (ThomasRbr), 107299
and 115165 (jswiergo) and 119505 (AgentsAlex) report it as a tautology, and commenters on 115165 note
that the 21st listed term is mistyped. This edition replaces it: it takes the definitions `IsUpDown`,
`bigReturns` and `T` word for word from the statement of oeis-a205493 (Sudharsan Rajendiran), adds
the array `M` and the column `a`, and states both conjectures of the entry.

Earlier work. Issue 388338 (chalu72, 2026-12-27) with the branch oeis-a205494-corrected of
https://github.com/chalu72/open-math-agents (commit 63f91c55f6) proves in Lean that the column
n ↦ T(n + 6, 4) has the generating function of the entry, that the listed terms agree with it for
n < 20, and that the 21st listed term does not; it says that the row half of Conjecture 1 and
Conjecture 2 are not claimed there, and its statement contains neither. Its Lean is not used here.
Conjecture 1 is the case k = 4 of the symmetry T(N, k) = T(N, N - 2 - k) of the zig-zag Eulerian
numbers, which is known: the zig-zag poset is graded, and the P-Eulerian polynomial of a graded
poset is symmetric (R. P. Stanley, Ordered structures and partitions, Mem. Amer. Math. Soc. 119,
1972); T. K. Petersen and Y. Zhuang, Zig-zag Eulerian polynomials, arXiv:2403.07181 (2024), note the
symmetry (from a result of Brändén) and, after Coons and Sullivant (arXiv:1901.07443), the reading by
big returns. Conjecture 2 is the case k = 4 of Jeffery's Conjecture 3 of A205497; issue 236692
(CydeWeys, on oeis-a205493) reports that family as proved by Xin and Zhong (arXiv:2201.02376). In
Lean: Per Alexandersson's library RealRooted (https://github.com/PerAlexandersson/RealRooted)
proves real-rootedness of the swap enumerator of up-down permutations but does not state the
symmetry; the isitsolved receipt 10a8f1a08190 (FL05, 2026-12-20) checks the symmetry for n <= 140 by
native_decide from the order-polynomial identity taken as input. I found no Lean proof of either
conjecture for row 4.

Conventions (as in oeis-a205493): a permutation of length `n` is `σ : Equiv.Perm (Fin n)`, read as
the word `σ 0, σ 1, ..., σ (n-1)` with letters `0..n-1`; up-down means `σ i < σ (i+1)` for even `i`
and `σ i > σ (i+1)` for odd `i`; the position of letter `j` is `σ.symm j`, and `(j, j+1)` is a big
return when `σ.symm j > σ.symm (j+1) + 1`.
-/

namespace OMA.S_oeis_a205494_c2

/-- The word `σ 0, σ 1, ...` is up-down: it rises at even positions and falls at odd positions. -/
abbrev IsUpDown {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, j.val = i.val + 1 → (Even i.val → σ i < σ j) ∧ (Odd i.val → σ j < σ i)

/-- Number of big returns: letters `j` such that `j` appears more than one place to the right of
`j + 1`. -/
def bigReturns {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n =>
    p.2.val = p.1.val + 1 ∧ (σ.symm p.2).val + 1 < (σ.symm p.1).val).card

/-- The zig-zag Eulerian number `T(n, k)` (A205497): up-down permutations of length `n` with
exactly `k` big returns. -/
def T (n k : ℕ) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => IsUpDown σ ∧ bigReturns σ = k).card

/-- The array `M` of A205497: `M r c` is the entry in row `r` and column `c`, on antidiagonal
`r + c`, which is row `r + c + 2` of the triangle: `M(r, c) = T(r + c + 2, c)`. -/
def M (r c : ℕ) : ℕ := T (r + c + 2) c

/-- A205494(n) = M(n, 4) = T(n + 6, 4), offset 0: column 4 of the array. -/
def a (n : ℕ) : ℕ := T (n + 6) 4

/-- Conjecture 1 of A205494 (`a(n) = M(n, 4) = M(4, n)` for all `n`) and Conjecture 2
(`a(n+1)/a(n) → w^4 - 3w^2 + 1` with `w = 2 cos(π/11)`). -/
theorem main :
    (∀ n : ℕ, a n = M n 4 ∧ M n 4 = M 4 n) ∧
      Filter.Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / (a n : ℝ)) Filter.atTop
        (nhds ((2 * Real.cos (Real.pi / 11)) ^ 4 - 3 * (2 * Real.cos (Real.pi / 11)) ^ 2 + 1)) := by
  sorry

end OMA.S_oeis_a205494_c2
