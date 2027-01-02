-- corrects: oeis-a182904
import Mathlib

/-!
# A182904: the recurrence for the number of peakless weighted lattice paths

Source: https://oeis.org/A182904
Credit: @pankajarm (the recurrence for the coefficients of the g.f., kept here as the first conjunct, is the
theorem of the earlier edition by @vivanpoddar).

The problem text of the site reads:

  Let $L_n$ be the set of lattice paths of weight $n$ that start at $(0,0)$, end on the horizontal axis (they may go below it), and use four kinds of steps:
  - $h=(1,0)$ of weight $1$,
  - $H=(1,0)$ of weight $2$,
  - $u=(1,1)$ of weight $2$,
  - $d=(1,-1)$ of weight $1$.

  The weight of a path is the sum of the weights of its steps. A *peak* is a $u$-step immediately followed by a $d$-step. Let $a(n)$ (OEIS A182904) be the number of paths in $L_n$ with no peaks; $a(0)=1$ (the empty path).

  Prove or disprove: for all $n\ge7$,
  $$n\,a(n)+(n-2)\,a(n-1)+(10-7n)\,a(n-2)-3(n-2)\,a(n-3)-(n-2)\,a(n-4)+(14-5n)\,a(n-5)+(18-5n)\,a(n-6)+3(n-4)\,a(n-7)=0.$$

  The first values are $1,1,2,4,9,21,48,112,263,623,\dots$

  **What counts as a solution**: a proof of the recurrence for all $n\ge7$, or an explicit $n$ for which it fails.

The entry (Emeric Deutsch, Dec 16 2010; read on oeis.org on 2027-01-01) says:

  Number of weighted lattice paths in L_n having no peaks. The members of L_n are paths of weight n that
  start at (0,0), end on the horizontal axis and whose steps are of the following four kinds: an (1,0)-step
  with weight 1, an (1,0)-step with weight 2, a (1,1)-step with weight 2, and a (1,-1)-step with weight 1.
  The weight of a path is the sum of the weights of its steps. A peak is a (1,1)-step followed by a
  (1,-1)-step.
  G.f.: g=1/sqrt(1-2z-z^2-z^4-2z^5+z^6).
  Conjecture: n*a(n) +(n-2)*a(n-1) +(-7*n+10)*a(n-2) +3*(-n+2)*a(n-3) +(-n+2)*a(n-4) +(-5*n+14)*a(n-5)
  +(-5*n+18)*a(n-6) +3*(n-4)*a(n-7)=0. - R. J. Mathar, Jun 14 2016
  1,1,2,4,9,21,48,112,263,623,1484,3550,8525,20537,... (offset 0)

Earlier edition. The edition oeis-a182904 (statement by @vivanpoddar, pull request 19098; proof by
@vivanpoddar, pull request 24654, merged 2026-11-28, shortened in pull requests 48366 by @romechenko,
55650 by @colorcatalyst, 130098 by @jacksundaynature and 292573 by @mikkolaaks0) does not count paths: it
defines a(n) as the coefficient of x^n of the g.f. of the entry and proves Mathar's recurrence for those
coefficients. The site asks the question for a(n) defined as the number of peakless paths in L_n. That the
path count has this g.f. is stated in the entry without proof, and the earlier edition does not prove it.
This edition keeps the definitions R, S and the g.f. coefficients of that edition word for word (the
coefficient sequence is renamed `aGF`) and keeps its theorem as the first conjunct. What is new is the
second conjunct: the recurrence for a(n) defined as the number of peakless paths, exactly as in the site
text. Its proof shows, in Lean, that the path count has the g.f. of the entry and then uses the first
conjunct.

What is stated.
* A path is its list of steps (`List Step`); it starts at (0,0), each step moves one unit to the right,
  and its end point has y-coordinate `endHeight p`, the sum of the rises (0, 0, +1, -1 for h, H, u, d).
  It ends on the horizontal axis iff `endHeight p = 0`; it may go below the axis on the way.
* The weight `pathWeight p` is the sum of the step weights (1, 2, 2, 1 for h, H, u, d), so L_n is the set
  of lists with `pathWeight p = n` and `endHeight p = 0`; the empty path is the only member of L_0.
* A peak is a u-step immediately followed by a d-step: `[u, d]` is a contiguous sublist (`<:+:`).
* `a n` is the number (`Nat.card`) of lists in L_n with no peak. (The set is finite; the proof shows it.)
* `main`: the first conjunct is the theorem of the earlier edition for the g.f. coefficients `aGF`; the
  second is the recurrence of the site text for the path count a(n), for all n >= 7, with the site's
  signs and grouping, read in ℚ (natural subtraction n - i is harmless because n >= 7).

Earlier work. The recurrence for the coefficients of the g.f. was proved earlier (isitsolved paper
iis:2611.00226, 2026-11-28, by a holonomic operator computation, and the Lean proof of the earlier edition
named above; review issue 343706 by @drdedge, 2026-12-23). Searches on 2027-01-01 (issues and pull
requests of lefttosolve2/open-math-agents for a182904 and a182903, chalu72's corrected branches, public
Lean code for A182904, falker47/oeis-recurrences, NOELOO6/lean-conjecture-proofs, PythonProgrammer77's
branches, fredKratz/expositions, which holds a copy of the parent proof) found no Lean statement or proof
that counts the paths. The g.f. itself is the entry's (Deutsch); its Lean proof here (a first-letter
decomposition by end height and the kernel method) is not claimed as new mathematics.
-/

namespace OMA.S_oeis_a182904_c2

open PowerSeries

/-- The radicand of the generating function. -/
noncomputable def R : PowerSeries ℚ := 1 - 2 * X - X ^ 2 - X ^ 4 - 2 * X ^ 5 + X ^ 6

/-- The square root of the radicand with constant term 1: (1 + X)^(1/2) evaluated at R - 1. -/
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

/-- The sequence of the earlier edition (there named `a`): the coefficient of x^n of the
generating function of the entry. -/
noncomputable def aGF (n : ℕ) : ℚ :=
  coeff n
    ((S)
      * (1 - 2 * X - X ^ 2 - X ^ 4 - 2 * X ^ 5 + X ^ 6 : PowerSeries ℚ)⁻¹)

/-- The four kinds of steps: `h` = (1,0) of weight 1, `H` = (1,0) of weight 2,
`u` = (1,1) of weight 2, `d` = (1,-1) of weight 1. -/
inductive Step
  | h
  | H
  | u
  | d
  deriving DecidableEq

/-- The weight of a step. -/
def Step.weight : Step → ℕ
  | .h => 1
  | .H => 2
  | .u => 2
  | .d => 1

/-- The change of the y-coordinate made by a step. -/
def Step.rise : Step → ℤ
  | .h => 0
  | .H => 0
  | .u => 1
  | .d => -1

/-- A path from (0,0) is its list of steps; its weight is the sum of the weights of its steps. -/
def pathWeight (p : List Step) : ℕ := (p.map Step.weight).sum

/-- The y-coordinate of the end point of a path that starts at (0,0). -/
def endHeight (p : List Step) : ℤ := (p.map Step.rise).sum

/-- A peak is a `u`-step immediately followed by a `d`-step. -/
def HasPeak (p : List Step) : Prop := [Step.u, Step.d] <:+: p

/-- a(n) of A182904: the number of paths in L_n (weight n, start at (0,0), end on the horizontal
axis) with no peaks. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {p : List Step // pathWeight p = n ∧ endHeight p = 0 ∧ ¬ HasPeak p}

/-- The parent's recurrence for the coefficients of the g.f. (kept from the earlier edition), and
the recurrence of the site text for the number a(n) of peakless paths. -/
theorem main :
    (∀ n : ℕ, 7 ≤ n →
      (n : ℚ) * aGF n + ((n : ℚ) - 2) * aGF (n - 1) + (-7 * (n : ℚ) + 10) * aGF (n - 2)
        + (-3 * (n : ℚ) + 6) * aGF (n - 3) + (-(n : ℚ) + 2) * aGF (n - 4)
        + (-5 * (n : ℚ) + 14) * aGF (n - 5) + (-5 * (n : ℚ) + 18) * aGF (n - 6)
        + (3 * (n : ℚ) - 12) * aGF (n - 7) = 0) ∧
    (∀ n : ℕ, 7 ≤ n →
      (n : ℚ) * a n + ((n : ℚ) - 2) * a (n - 1) + (10 - 7 * (n : ℚ)) * a (n - 2)
        - 3 * ((n : ℚ) - 2) * a (n - 3) - ((n : ℚ) - 2) * a (n - 4)
        + (14 - 5 * (n : ℚ)) * a (n - 5) + (18 - 5 * (n : ℚ)) * a (n - 6)
        + 3 * ((n : ℚ) - 4) * a (n - 7) = 0) := by
  sorry

end OMA.S_oeis_a182904_c2
