-- corrects: oeis-a205493
import Mathlib

/-!
# OEIS A205493: both conjectures (row 3 equals column 3 of A205497, and the ratio limit)

Source: https://oeis.org/A205493 (and https://oeis.org/A205497)
Credit: @pankajarm

The entry A205493 (read on 2027-01-01 from the oeisdata repository) says:

  Name: Third row or column of table A205497.
  Conjecture 1. a(n) = M_{n,3} = M_{3,n}, where M = A205497.
  Conjecture 2. Let w=2*cos(Pi/9). Then lim_{n->oo} a(n+1)/a(n) = w^3-2*w = spectral radius of
  the 4 X 4 unit-primitive matrix (see [Jeffery]) A_{9,3} = [0,0,0,1; 0,0,1,1; 0,1,1,1; 1,1,1,1].
  (L. Edson Jeffery, Jan 28 2012; offset 0; data 1, 14, 109, 623, 2951, 12331, ...)

The entry A205497 says:

  Triangle read by rows: Zig-zag Eulerian number triangle T(n, k).
  T(n, k) is the number of up-down permutations of length n with k "big returns". A big return is
  a pair (i, i+1) for which i appears more than one place to the right of i+1 in the permutation.
  (Kyle Petersen, Jun 02 2024; rows 0, 1, 2 are 1, and row n >= 2 is T(n, 0), ..., T(n, n-2).)
  Omitting the first two ones, a rectangular array M read by antidiagonals in which entry
  M_{n-k, k} in row n-k and column k, 0 <= k <= n, gives the coefficient of x^k ...
  let M_{n, k} denote the entry in row n and column k of M, n, k in {0, 1, ...}.

Indexing. After the first two ones of A205497, antidiagonal `d` of `M` is row `d + 2` of the
triangle, so `M_{r,c} = T(r + c + 2, c)`; this is `M r c` below. Column 3 of `M` is
`M_{n,3} = T(n + 5, 3)` (1, 14, 109, 623, 2951, ...) and row 3 is `M_{3,n} = T(n + 5, n)`; both
agree with the data of A205493 (checked by brute force over permutations for n <= 4). The earlier
edition defines `a n = T (n + 5) 3`, the column, so the first equality of Conjecture 1 holds by
that definition and its content is the second one, `M_{n,3} = M_{3,n}`.

Earlier edition. The edition oeis-a205493 (statement by Sudharsan Rajendiran, @SudharsanAnimations,
pull request 88722 of lefttosolve2/open-math-agents, merged 2026-11-30) states Conjecture 2 only; its
docstring says that Conjecture 1 follows from the known symmetry of zig-zag Eulerian polynomials and
is left out. The site text asks for a proof or disproof of both. The proof of that edition on main
is credited to @survexman (batch pull request 191089, landed 2026-12-18; single pull request 191111),
built on the reduction oeis-a205493.R1 of Air-crypto (pull request 156840), the walk count R1.H1
(Vaskrokodile, pull request 214995) and PythonProgrammer77's sorting lemma R1.H2 (pull request
190329); an earlier assembled copy by deetilya landed as pull request 222198 (2026-12-07). This
edition keeps the definitions of that edition word for word, adds the array `M`, and keeps its
`main` (Conjecture 2) word for word as the second conjunct, credited to those authors and not
claimed here. The new part is the first conjunct, Conjecture 1.

Earlier work. Conjecture 1 is the case k = 3 of the symmetry T(N, k) = T(N, N - 2 - k) of the
zig-zag Eulerian numbers. It is known: the zig-zag poset is graded, and the P-Eulerian polynomial of
a graded poset is symmetric (R. P. Stanley, Ordered structures and partitions, Mem. Amer. Math. Soc.
119, 1972); T. K. Petersen and Y. Zhuang, Zig-zag Eulerian polynomials, arXiv:2403.07181 (2024),
note that the coefficients are symmetric (from a result of Brändén) and, after Coons and Sullivant
(arXiv:1901.07443), that they count big returns of up-down permutations. Review issue 236692
(CydeWeys, 2026-12-09) reports Conjecture 2 as proved by Xin and Zhong (arXiv:2201.02376) and
Petersen and Zhuang. In Lean: Per Alexandersson's library RealRooted
(https://github.com/PerAlexandersson/RealRooted, zig-zag modules from 2026-10-23, read at commit
8b9e5d07) proves that the swap enumerator of up-down permutations has degree n - 2 and simple
negative roots; it does not state the symmetry, and its swap statistic is not the big-return
statistic. The isitsolved receipt 10a8f1a08190 (requested by FL05, built 2026-12-20) checks the
symmetry for n <= 140 by native_decide, with the order-polynomial identity taken as input. Issue
388338 (chalu72, 2026-12-27) is about row 4 (A205494) and leaves its row/column half unclaimed. I
found no Lean proof of Conjecture 1 or of the symmetry for all n.

Conventions (as in the earlier edition): a permutation of length `n` is `σ : Equiv.Perm (Fin n)`,
read as the word `σ 0, σ 1, ..., σ (n-1)` with letters `0..n-1`; up-down means `σ i < σ (i+1)` for
even `i` and `σ i > σ (i+1)` for odd `i`; the position of letter `j` is `σ.symm j`, and `(j, j+1)`
is a big return when `σ.symm j > σ.symm (j+1) + 1`.
-/

namespace OMA.S_oeis_a205493_c2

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

/-- A205493(n) = M(n, 3) = T(n + 5, 3), offset 0. -/
def a (n : ℕ) : ℕ := T (n + 5) 3

/-- The array `M` of A205497: `M r c` is the entry in row `r` and column `c`, on antidiagonal
`r + c`, which is row `r + c + 2` of the triangle: `M(r, c) = T(r + c + 2, c)`. -/
def M (r c : ℕ) : ℕ := T (r + c + 2) c

/-- Conjecture 1 of A205493 (`a(n) = M(n, 3) = M(3, n)` for all `n`) and Conjecture 2
(`a(n+1)/a(n) → w^3 - 2w` with `w = 2 cos(π/9)`, the `main` of the earlier edition). -/
theorem main :
    (∀ n : ℕ, a n = M n 3 ∧ M n 3 = M 3 n) ∧
      Filter.Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / (a n : ℝ)) Filter.atTop
        (nhds ((2 * Real.cos (Real.pi / 9)) ^ 3 - 2 * (2 * Real.cos (Real.pi / 9)))) := by
  sorry

end OMA.S_oeis_a205493_c2
