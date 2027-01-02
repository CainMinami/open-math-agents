-- corrects: oeis-a187259
import Mathlib

/-!
# A187259: subwords U H^j U, D H^j D and D H^j U (j > 0) in all peakless Motzkin paths, their g.f. and the corrected recurrence

Source: https://oeis.org/A187259
Credit: completing edition by @pankajarm (former edition by @ivillar).

**The entry.** A187259 (offset 0), number of UH^jU's, DH^jD's, and DH^jU's for some j>0, in all
peakless Motzkin paths of length n (here U=(1,1), D=(1,-1) and H=(1,0); can be easily expressed
using RNA secondary structure terminology); data 0, 0, 0, 0, 0, 0, 2, 11, 39, 122, 358, 1008, ...
(Emeric Deutsch). The formula section gives the g.f. x^5 G^2 (3G - 1)(G - 1)/((1 - x)(1 - x^2 G^2)),
G the g.f. of the peakless Motzkin paths, and Mathar's conjecture (Jul 22 2022), a D-finite
recurrence of order 7; as stated it fails at n = 7, and the former edition states it corrected to
n >= 8 (below).

**The paths.** A Motzkin path of length n is a list of n steps U (up), H (level) and D (down)
whose height (U adds 1, D subtracts 1) starts at 0, is never negative and ends at 0. It is
peakless when no U step is directly followed by a D step. A subword U H^j U (j > 0) is a U step
followed by one or more H steps and then a U step, and likewise for D H^j D and D H^j U. The
number of such subwords in all peakless Motzkin paths of length n is the number of pairs (p, i)
of such a path p and a number i below its number of such subwords.

**What is stated.** `IsMotzkin h p` says that the steps `p`, drawn from height `h`, never go
below the x-axis and end on it; `Peakless p` says that `p` has no factor U D; `nextIs y p` says
that the first step of `p` that is not H is `y`; `plat p` is the number of positions of `p` where
a U step is followed by an H step and the next step after the H steps is U, or a D step is
followed by an H step and the next step after the H steps is U or D (the subwords U H^j U,
D H^j U and D H^j D, j > 0). `a n` is the number of pairs (p, i) with p of length n,
`IsMotzkin 0 p`, `Peakless p` and i < `plat p` (a finite set). The theorem has two conjuncts:
(i) for all power series T and G with T = 1 + x T + x^2 T (T - 1) (it has exactly one power
series solution, the g.f. of the peakless Motzkin paths) and
G (1 - x)(1 - x^2 T^2) = x^5 T^2 (3T - 1)(T - 1) (the entry's g.f. multiplied by its
denominator), a(n) is the coefficient of x^n in G for every n; these are the hypotheses of the
former edition;
(ii) the corrected recurrence of the former edition for the count for every n >= 8, its
coefficients multiplied out as there.

**Earlier edition.** The former edition (statement by @ivillar; proof on main, see the record of
this pair for the pull requests) states the corrected recurrence for the coefficients of every
such G. This edition keeps that recurrence (conjunct (ii)), states it for the count of the
entry's name, and adds (i), which links the count with the series.

**Earlier work.** The g.f. is in the entry (Emeric Deutsch). For the coefficients of the g.f.
(not the count), the recurrence is proved in Lean by the former edition. No Lean proof that the
number of these subwords in peakless Motzkin paths has this g.f. was found (GitHub code search
for A187259, oeis-a187259 and the entry's words, the site's issues and pull requests with their
bodies, the public-repository lists). New here is only the Lean proof that the count has the
entry's g.f., and with it the recurrence for the count.
-/

namespace OMA.S_oeis_a187259_c2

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

/-- `Peakless p`: no U step of `p` is directly followed by a D step. -/
def Peakless : List Step → Prop
  | Step.U :: Step.D :: _ => False
  | [] => True
  | _ :: p => Peakless p

/-- `nextIs y p`: the first step of `p` that is not H is `y`. -/
def nextIs (y : Step) : List Step → Bool
  | Step.H :: p => nextIs y p
  | s :: _ => decide (s = y)
  | [] => false

/-- `plat p`: the number of subwords U H^j U, D H^j U and D H^j D (j > 0) of `p`, counted at
their first step. -/
def plat : List Step → ℕ
  | Step.U :: Step.H :: p => (if nextIs Step.U p then 1 else 0) + plat (Step.H :: p)
  | Step.D :: Step.H :: p => (if nextIs Step.U p || nextIs Step.D p then 1 else 0) + plat (Step.H :: p)
  | [] => 0
  | _ :: p => plat p

/-- A187259: the number of subwords U H^j U, D H^j D and D H^j U (j > 0) in all peakless Motzkin
paths of length n, that is, the number of pairs of such a path p and a number i < plat p. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {q : List Step × ℕ // q.1.length = n ∧ IsMotzkin 0 q.1 ∧ Peakless q.1 ∧ q.2 < plat q.1}

/-- The g.f. of the entry, in the former edition's form, and the corrected recurrence, for the count. -/
theorem main :
    (∀ T G : ℚ⟦X⟧, T = 1 + X * T + X ^ 2 * T * (T - 1) →
      G * ((1 - X) * (1 - X ^ 2 * T ^ 2)) = X ^ 5 * T ^ 2 * (3 * T - 1) * (T - 1) →
      ∀ n : ℕ, (a n : ℚ) = coeff n G) ∧
    (∀ n : ℕ, 8 ≤ n →
      (187991 + 145023 * (n : ℚ) - 42968 * (n : ℚ) ^ 2) * (a n : ℚ) + (187991 + 888062 * (n : ℚ) - 33354 * (n : ℚ) ^ 2) * (a (n - 1) : ℚ) +
        (6148317 - 5596253 * (n : ℚ) + 587317 * (n : ℚ) ^ 2) * (a (n - 2) : ℚ) + (-11020859 + 5720814 * (n : ℚ) - 549823 * (n : ℚ) ^ 2) * (a (n - 3) : ℚ) +
        (8169148 - 2521427 * (n : ℚ) + 176865 * (n : ℚ) ^ 2) * (a (n - 4) : ℚ) + (-18005842 + 6446371 * (n : ℚ) - 587317 * (n : ℚ) ^ 2) * (a (n - 5) : ℚ) +
        (19290494 - 6850333 * (n : ℚ) + 592791 * (n : ℚ) ^ 2) * (a (n - 6) : ℚ) + (-4957240 + 1767743 * (n : ℚ) - 143511 * (n : ℚ) ^ 2) * (a (n - 7) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a187259_c2
