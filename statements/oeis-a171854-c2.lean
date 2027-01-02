-- corrects: oeis-a171854
import Mathlib

/-!
# A171854: the ladders in all peakless Motzkin paths, the g.f. and Mathar's recurrence

Source: https://oeis.org/A171854
Credit: completing edition by @pankajarm (former edition by @ivillar).

**The entry.** A171854 (offset 0), Number of ladders in all peakless Motzkin paths of length n
(n>=0); data 0, 0, 0, 1, 3, 7, 19, 50, 129, 334, 862, 2220, 5715, ... (Emeric Deutsch). Comment: A
string of consecutive up steps U_1, U_2, ..., U_m and their matching down steps D_1, D_2, ..., D_m
are said to form a ladder if (i) D_1, D_2, ..., D_m are consecutive steps and (ii) the sequence of
pairs (U_j, D_j) (j=1,2,...,m) is maximal. For example, in the path (UU)[U]H[D]H(DD), where
U=(1,1), H=(1,0), D=(1,-1), we have 2 ladders, shown between parentheses and square brackets,
respectively. Example: a(5)=7 (each of the eight peakless Motzkin paths of length 5 but HHHHH has
one ladder). Formula section:
  G.f. = z^2*(1-z^2)*g^2*(g-1)/(1-z^2*g^2), where g=g(z) is the g.f. of the number of peakless
  Motzkin paths (A004148), defined by g = 1 + z*g + z^2*g*(g-1).
  Conjecture D-finite with recurrence -(n+2)*(1390*n-8929)*a(n) +(4884*n^2-25542*n-20107)*a(n-1)
  +(60*n^2-6110*n-2249)*a(n-2) +(-5080*n^2+49134*n-115735)*a(n-3) +(-8476*n^2+66210*n-98877)*a(n-4)
  +(-3652*n^2+41338*n-109281)*a(n-5) +(2878*n-9993)*(n-7)*a(n-6)=0. - R. J. Mathar, Jul 22 2022

**The paths and the ladders.** A Motzkin path has steps U, H, D, goes from (0,0) to (n,0) and
never goes below the x-axis; it is peakless if no U step is immediately followed by a D step. A U
step and its matching D step (the first later step that comes back to the height the U step
starts from) are a pair; writing the path as A ++ U :: C ++ D :: B, the two marked steps are a
pair exactly when C is a Motzkin path (drawn from the height after the U step), and different
ways give different pairs. The pairs (U_j, D_j) of a ladder are nested, U_(j+1) right after U_j
and D_(j+1) right before D_j; a pair is the first (outermost) pair of its ladder exactly when it
is not directly preceded by a U step and directly followed by a D step (those two steps would be
a pair, as the path between them goes back to their height), and each ladder has one first pair.
So the number of ladders of a path is the number of ways of writing it as A ++ U :: C ++ D :: B
with C a Motzkin path and not both A ending with U and B starting with D.

**What is stated.** A path is its list of steps. `IsMotzkin h p` says that the steps `p`, drawn
from a point at height `h`, never go below the x-axis and end on it; `NoPeak p` says that no U
step of `p` is immediately followed by a D step; `lad A B C` is the list A ++ U :: (C ++ D :: B).
`a n` is the number of triples ((A, B), C) for which `lad A B C` has length n, `IsMotzkin 0` and
`NoPeak` hold, `IsMotzkin 0 C` holds, and not both A ends with U and B starts with D (a finite
set), so it is the number of ladders in all peakless Motzkin paths of length n (a Python
enumeration of these definitions gives the data above up to n = 10). The theorem keeps the
hypotheses of the former edition: `T` is a power series with T = 1 + x T + x^2 T (T - 1) (the g.f.
g of the entry; the equation has only this power series solution) and `G` satisfies
G (1 - x^2 T^2) = x^2 (1 - x^2) T^2 (T - 1) (the entry's g.f.). It has two conjuncts:
(i) for every n, a(n) is the coefficient of x^n in `G`, so the count is the former edition's
coefficient sequence;
(ii) Mathar's recurrence for the count for every n >= 7, the range of the former edition (at
n = 6 the recurrence fails on the data, as the former edition notes), its coefficients multiplied
out as there.

**Earlier edition.** The former edition (statement and proof by @ivillar, as their files say)
states the recurrence for the coefficients of `G`, for n >= 7, and proves it. This edition keeps
that recurrence (conjunct (ii)), states it for the count of the entry's name, and adds (i), which
links the count with the series.

**Earlier work.** The g.f. is in the entry (Emeric Deutsch), see also eq. (65) in Hofacker,
Schuster and Stadler (Discrete Appl. Math. 88, 1998), cited there. For the coefficients of the
g.f. (not the count of ladders), the recurrence is proved in Lean by the former edition. No Lean
proof that the ladders of peakless Motzkin paths have this g.f. was found (the entry's links, the
site's review files, the public Lean libraries we check, the lists of other pairs). New here is
only the Lean proof that the count has the entry's g.f., and with it the recurrence for the count.
-/

namespace OMA.S_oeis_a171854_c2

open PowerSeries

/-- The steps of a Motzkin path: U = (1,1), H = (1,0), D = (1,-1). -/
inductive Step
  | U
  | H
  | D
  deriving DecidableEq

/-- `IsMotzkin h p`: the steps `p`, drawn from a point at height `h`, never go below the x-axis
and end on it. A D step from height 0 would go below the axis. -/
def IsMotzkin : ℕ → List Step → Prop
  | h, [] => h = 0
  | h, Step.U :: p => IsMotzkin (h + 1) p
  | h, Step.H :: p => IsMotzkin h p
  | 0, Step.D :: _ => False
  | h + 1, Step.D :: p => IsMotzkin h p

/-- `NoPeak p`: no U step of `p` is immediately followed by a D step. -/
def NoPeak : List Step → Prop
  | [] => True
  | Step.U :: Step.D :: _ => False
  | Step.U :: p => NoPeak p
  | Step.H :: p => NoPeak p
  | Step.D :: p => NoPeak p

/-- `lad A B C`: the path A ++ U :: (C ++ D :: B), the U step and the D step marked. -/
def lad (A B C : List Step) : List Step := A ++ Step.U :: (C ++ Step.D :: B)

/-- A171854: the number of ladders in all peakless Motzkin paths of length n, that is, the number
of first pairs of ladders in these paths. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {q : (List Step × List Step) × List Step //
    (lad q.1.1 q.1.2 q.2).length = n ∧ IsMotzkin 0 (lad q.1.1 q.1.2 q.2) ∧
      NoPeak (lad q.1.1 q.1.2 q.2) ∧ IsMotzkin 0 q.2 ∧
      ¬ (q.1.1.getLast? = some Step.U ∧ q.1.2.head? = some Step.D)}

/-- The g.f. of the entry and Mathar's recurrence (n >= 7), for the count of ladders itself. -/
theorem main : ∀ T G : ℚ⟦X⟧, T = 1 + X * T + X ^ 2 * T * (T - 1) →
    G * (1 - X ^ 2 * T ^ 2) = X ^ 2 * (1 - X ^ 2) * T ^ 2 * (T - 1) →
    (∀ n : ℕ, (a n : ℚ) = coeff n G) ∧
    (∀ n : ℕ, 7 ≤ n →
      (17858 + 6149 * (n : ℚ) - 1390 * (n : ℚ) ^ 2) * (a n : ℚ)
        + (-20107 - 25542 * (n : ℚ) + 4884 * (n : ℚ) ^ 2) * (a (n - 1) : ℚ)
        + (-2249 - 6110 * (n : ℚ) + 60 * (n : ℚ) ^ 2) * (a (n - 2) : ℚ)
        + (-115735 + 49134 * (n : ℚ) - 5080 * (n : ℚ) ^ 2) * (a (n - 3) : ℚ)
        + (-98877 + 66210 * (n : ℚ) - 8476 * (n : ℚ) ^ 2) * (a (n - 4) : ℚ)
        + (-109281 + 41338 * (n : ℚ) - 3652 * (n : ℚ) ^ 2) * (a (n - 5) : ℚ)
        + (69951 - 30139 * (n : ℚ) + 2878 * (n : ℚ) ^ 2) * (a (n - 6) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a171854_c2
