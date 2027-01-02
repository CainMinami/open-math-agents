-- corrects: oeis-a005562
import Mathlib

/-!
# A005562: walks in the quarter plane ending at height 4, counted

Source: https://oeis.org/A005562 and https://oeis.org/A052174
Credit: completing edition by @pankajarm (former edition: statement by @wtho704, proof by @ivillar).

**The entry.** A005562 (offset 4): Number of walks on square lattice. Column y=4 of A052174.
Data 1, 5, 35, 140, 720, 2700, 12375, 45375, ... (from n = 4).
A052174: Triangle of numbers arising in enumeration of walks on square lattice.
The entries cite R. K. Guy, Catwalks, sandsteps and Pascal pyramids, J. Integer Sequences 3 (2000),
Article 00.1.6, where Section 4, Fig. 5 gives these numbers: the number of walks of n steps, each
N, S, E or W, starting at the origin and not straying outside the positive quadrant, which finish at
distance y from the x-axis (the first columns of Fig. 5 are A005558 to A005562). Formula section:
  a(n) = C(n+5, ceiling(n/2))*C(n+4, floor(n/2)) - C(n+5, ceiling((n-1)/2))*C(n+4, floor((n-1)/2)). - Paul D. Hanna, Apr 16 2004
  Conjecture: (n-3)*(n-4)*(2*n+1)*(n+7)*(n+6)*a(n) - 4*n*(n+1)*(2*n^2+4*n+51)*a(n-1) - 16*n^2*(n-1)*(2*n+3)*(n+1)*a(n-2) = 0. - R. J. Mathar, Apr 02 2017

**What is stated.** A walk of length `n` is a word `w : Fin n → Fin 4` of unit steps east, west,
north, south (`stepVec`); `pos w k` is the point reached after its first `k` steps, starting at the
origin (these two definitions are the ones of the merged statement oeis-a060897, by @chikchikchak).
The walk stays in the quarter plane when every visited point, the origin and the end point
included, has both coordinates at least `0`; `walkCount n` counts those walks whose end point has
height (second coordinate) 4, whatever its first coordinate. Empty cases: the walk of length `0`
is the empty word, which ends at the origin (height `0`), so `walkCount n = 0` for every `n < 4`
(no walk that short reaches height 4); the former edition's `a` is `0` there too, and the statement
holds for every `n`, the OEIS offset being 4.

Scope. The first conjunct is new: the number of walks equals the former edition's `a n`, defined by
Paul D. Hanna's binomial formula; so Hanna's formula holds for the count. The second conjunct is the
former edition's theorem, word for word (R. J. Mathar's recurrence for `a`, at the lengths where its
three terms are defined), so the recurrence holds for the count as well.

**Earlier edition.** The former edition oeis-a005562 (statement by @wtho704; proof by @ivillar,
site PR 26680) defines `a` by Hanna's formula (copied here word for word) and proves Mathar's
recurrence for it. It does not define the walks. This edition keeps that conjunct and adds the count.

**Earlier work.** Guy (paper written in 1991, published 2000) found the entries of Fig. 5 by summing his
formula (12) for the walks ending at each point of the quadrant; Hanna's formula is from 2004. The
proof here is the classical reflection principle: after a 45 degree turn the four steps become
pairs of independent steps of size one, and the reflections in the lines x = -1 and y = -1 give the
number of quadrant walks to each end point. No Lean statement or proof of this walk count was found
(upstream main has no oeis-a005562-c2, no site receipt or pull request names it, and it is not on
chalu72's corrected branches, PythonProgrammer77's research branches or our lane branches). New here
is only the Lean proof for the walks.
-/

namespace OMA.S_oeis_a005562_c2

/-- Column y of A052174 at walk length y + t. This is the binomial formula
of A005562 with its zero-based argument t. Pascal's identity gives the
equivalent parity formulas listed for the array A052174. -/
def column (y : ℕ) : ℕ → ℚ
  | 0 => 1
  | t + 1 =>
      let n := y + t + 1
      ((n + 1).choose ((t + 2) / 2) : ℚ) * n.choose ((t + 1) / 2) -
      ((n + 1).choose ((t + 1) / 2) : ℚ) * n.choose (t / 2)

/-- A005562 in its original indexing, with offset 4. -/
def a : ℕ → ℚ
  | 0 | 1 | 2 | 3 => 0
  | t + 4 => column 4 t

/-- The four unit steps of the square lattice: east, west, north, south (as in oeis-a060897). -/
def stepVec : Fin 4 → ℤ × ℤ := ![(1, 0), (-1, 0), (0, 1), (0, -1)]

/-- Position after the first `k` steps of the walk `w`, starting at the origin (as in oeis-a060897). -/
def pos {n : ℕ} (w : Fin n → Fin 4) (k : ℕ) : ℤ × ℤ :=
  ∑ i : Fin n, if i.val < k then stepVec (w i) else 0

/-- A005562(n): the number of walks of length `n` from the origin that stay in the quarter plane
`x ≥ 0, y ≥ 0` (all `n + 1` visited points) and end at height 4. -/
def walkCount (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun w : Fin n → Fin 4 =>
    (∀ k : Fin (n + 1), 0 ≤ (pos w k).1 ∧ 0 ≤ (pos w k).2) ∧ (pos w n).2 = 4)).card

/-- The number of walks is the former edition's `a n` (Hanna's formula) for every `n`, and the former
edition's theorem (Mathar's recurrence) holds for `a`. -/
theorem main :
    (∀ n : ℕ, (walkCount n : ℚ) = a n) ∧
    (∀ n : ℕ, 6 ≤ n →
    ((n : ℚ) - 3) * (n - 4) * (2 * n + 1) * (n + 7) * (n + 6) * a n -
    4 * n * (n + 1) * (2 * (n : ℚ) ^ 2 + 4 * n + 51) * a (n - 1) -
    16 * (n : ℚ) ^ 2 * (n - 1) * (2 * n + 3) * (n + 1) * a (n - 2) = 0) := by
  sorry

end OMA.S_oeis_a005562_c2
