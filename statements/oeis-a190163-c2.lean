-- corrects: oeis-a190163
import Mathlib

/-!
# A190163: subwords dh^ju (j >= 1) in all peakless Motzkin paths, their g.f. and Mathar's recurrence

Source: https://oeis.org/A190163
Credit: completing edition by @pankajarm (former edition by @ivillar).

**The entry.** A190163 (offset 0), number of subwords of type dh^ju (j>=1), where u=(1,1),
h=(1,0), and d=(1,-1), in all peakless Motzkin paths of length n (can be easily expressed using
RNA secondary structure terminology); data 0, 0, 0, 0, 0, 0, 0, 1, 5, 18, 58, 174, ... (Emeric
Deutsch). The formula section gives the g.f. x^5 g^2 (g - 1)^2/((1 - x)(1 - x^2 g^2)), where g
is the g.f. of the peakless Motzkin paths, g = 1 + x g + x^2 g (g - 1), and Mathar's conjecture
(Jul 22 2022): D-finite with recurrence
-4*(n+1)*(n-7)*a(n) +(13*n^2-85*n+28)*a(n-1) +(-7*n^2+52*n-41)*a(n-2) +(5*n^2-41*n+67)*a(n-3)
+(-13*n^2+103*n-197)*a(n-4) +(7*n-29)*(n-5)*a(n-5) -(n-5)*(n-6)*a(n-6) = 0.

**The paths.** A Motzkin path of length n is a list of n steps U (up), H (level) and D (down)
whose height (U adds 1, D subtracts 1) starts at 0, is never negative and ends at 0. It is
peakless when no U step is directly followed by a D step. A subword of type dh^ju (j >= 1) is a D
step followed by one or more H steps and then a U step. The number of such subwords in all
peakless Motzkin paths of length n is the number of pairs (p, i) of such a path p and a number i
below its number of such subwords.

**What is stated.** `IsMotzkin h p` says that the steps `p`, drawn from height `h`, never go
below the x-axis and end on it; `Peakless p` says that `p` has no factor U D; `hThenU p` says
that `p` starts with zero or more H steps followed by a U step; `dhu p` is the number of positions
of `p` where a D step is followed by an H step and then by H steps and a U step (a subword
dh^ju, j >= 1). `a n` is the number of pairs (p, i) with p of length n, `IsMotzkin 0 p`,
`Peakless p` and i < `dhu p` (a finite set). The theorem has two conjuncts:
(i) for all power series T and G with T = 1 + x T + x^2 T (T - 1) (it has exactly one power
series solution, the g.f. g above) and G (1 - x)(1 - x^2 T^2) = x^5 T^2 (T - 1)^2 (the entry's
g.f. multiplied by its denominator), a(n) is the coefficient of x^n in G for every n; these are
the hypotheses of the former edition;
(ii) Mathar's recurrence for the count for every n >= 6, the range of the former edition, its
coefficients multiplied out as there.

**Earlier edition.** The former edition (statement by @ivillar; proof on main, see the record of
this pair for the pull requests) states the recurrence for the coefficients of every such G. This
edition keeps that recurrence (conjunct (ii)), states it for the count of the entry's name, and
adds (i), which links the count with the series.

**Earlier work.** The g.f. is in the entry (Emeric Deutsch). For the coefficients of the g.f.
(not the count), the recurrence is proved in Lean by the former edition. No Lean proof that the
number of subwords dh^ju in peakless Motzkin paths has this g.f. was found (GitHub code search
for A190163, oeis-a190163 and the entry's words, the site's issues and pull requests with their
bodies, the public-repository lists). New here is only the Lean proof that the count has the
entry's g.f., and with it the recurrence for the count.
-/

namespace OMA.S_oeis_a190163_c2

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

/-- `hThenU p`: `p` starts with zero or more H steps followed by a U step. -/
def hThenU : List Step → Bool
  | Step.U :: _ => true
  | Step.H :: p => hThenU p
  | _ => false

/-- `dhu p`: the number of subwords D H^j U (j >= 1) of `p`, counted at their D step. -/
def dhu : List Step → ℕ
  | Step.D :: Step.H :: p => (if hThenU p then 1 else 0) + dhu (Step.H :: p)
  | [] => 0
  | _ :: p => dhu p

/-- A190163: the number of subwords dh^ju (j >= 1) in all peakless Motzkin paths of length n,
that is, the number of pairs of such a path p and a number i < dhu p. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {q : List Step × ℕ // q.1.length = n ∧ IsMotzkin 0 q.1 ∧ Peakless q.1 ∧ q.2 < dhu q.1}

/-- The g.f. of the entry, in the former edition's form, and Mathar's recurrence, for the count. -/
theorem main :
    (∀ T G : ℚ⟦X⟧, T = 1 + X * T + X ^ 2 * T * (T - 1) →
      G * ((1 - X) * (1 - X ^ 2 * T ^ 2)) = X ^ 5 * T ^ 2 * (T - 1) ^ 2 →
      ∀ n : ℕ, (a n : ℚ) = coeff n G) ∧
    (∀ n : ℕ, 6 ≤ n →
      (28 + 24 * (n : ℚ) - 4 * (n : ℚ) ^ 2) * (a n : ℚ) + (28 - 85 * (n : ℚ) + 13 * (n : ℚ) ^ 2) * (a (n - 1) : ℚ) +
        (-41 + 52 * (n : ℚ) - 7 * (n : ℚ) ^ 2) * (a (n - 2) : ℚ) + (67 - 41 * (n : ℚ) + 5 * (n : ℚ) ^ 2) * (a (n - 3) : ℚ) +
        (-197 + 103 * (n : ℚ) - 13 * (n : ℚ) ^ 2) * (a (n - 4) : ℚ) + (145 - 64 * (n : ℚ) + 7 * (n : ℚ) ^ 2) * (a (n - 5) : ℚ) +
        (-30 + 11 * (n : ℚ) - (n : ℚ) ^ 2) * (a (n - 6) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a190163_c2
