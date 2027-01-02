-- corrects: oeis-a257515
import Mathlib

/-!
# A257515: 3-generalized 2-Motzkin paths with no H = (3,0) at odd level, their g.f. and Mathar's recurrence

Source: https://oeis.org/A257515
Credit: completing edition by @pankajarm (former edition by @vivanpoddar and @bepolabs).

**The entry.** A257515 (offset 0), Number of 3-generalized 2-Motzkin paths of length n with no
level steps H=(3,0) at odd level; data 1, 0, 1, 2, 2, 4, 9, 12, 26, 48, 90, 172, ... Formula
section:
  G.f.: (1-2*x^3-sqrt((1-2x^3)*(1-4*x^2-2*x^3)))/(2*x^2*(1-2*x^3)).
  Conjecture: (n+2)*a(n) +(n+1)*a(n-1) +(n+4)*a(n-2) +4*(-2*n+3)*a(n-3) +4*(-6*n+17)*a(n-4)
  +4*(-3*n+10)*a(n-5) +4*(3*n-11)*a(n-6) +4*(11*n-50)*a(n-7) +20*(n-6)*a(n-8)=0. - R. J. Mathar,
  Jun 07 2016

**The paths.** A 3-generalized 2-Motzkin path of length n is a lattice path from (0,0) to (n,0)
with steps U = (1,1), D = (1,-1) and level steps H = (3,0), each H carrying one of 2 colors,
that never goes below the x-axis; an H step is at level j when it runs along the line y = j
(the data agree: a(2) = 1 counts UD, a(3) = 2 counts the two colored H on the axis, a(4) = 2
counts UDUD and UUDD, a(5) = 4 counts HUD and UDH in 2 colors each, while UHD is excluded as its
H is at level 1).

**What is stated.** A path is its list of steps (`Step.H c` is the (3,0)-step of color
`c : Fin 2`). `xLength p` is the length of the projection on the x-axis (1 for U and D, 3 for H).
`IsMotzkin h p` says that the steps `p`, drawn from a point at height `h`, never go below the
x-axis and end on it (a D step from height 0 is not allowed); `levelHeights h p` lists the
heights of the H steps of `p` drawn from height `h`. `a n` is the number of lists `p` with
`xLength p = n` and `IsMotzkin 0 p` whose H steps all have even heights (a finite set). The
theorem has two conjuncts:
(i) for every n, a(n) is the coefficient of x^(n+2) in (1 - 2x^3 - S)/(2 - 4x^3), S the power
series square root of 1 - 4x^2 - 4x^3 + 8x^5 + 4x^6 = (1 - 2x^3)(1 - 4x^2 - 2x^3) with
constant term 1 (the binomial series (1 + X)^(1/2) evaluated at the radicand minus 1); this is
the entry's g.f. (the division by x^2 is the shift of the index by 2), the normal form used as
the definition of a(n) by the former edition, so (i) says that the count is the former
edition's a(n);
(ii) Mathar's recurrence for the count for every n >= 8, the range of the former edition (the
recurrence involves a(n-8) and the offset is 0), its coefficients multiplied out as there.

**Earlier edition.** The former edition (statement by @vivanpoddar, site PR 18599; proof by
@bepolabs, PR 114312, shortened by @jacksundaynature in PR 132488 and in @mikkolaaks0's batch PR
292573) takes the g.f. as the definition of a(n) and proves the recurrence for its coefficients.
This edition keeps that recurrence (conjunct (ii)), states it for the count of the entry's name,
and adds (i), which links the count with the series.

**Earlier work.** The g.f. is José Luis Ramírez Ramírez's (the entry's author, Apr 27 2015). For
the coefficients of the g.f. (not the count), the recurrence is proved in Lean by the former
edition and was decided true by computer algebra in the isitsolved journal, iis:2611.00219
(noted in site issue 317344 by @Cameron-Lyons); a dossier on the former proof is at
oneski/left-to-solve-dossiers, dossiers/oeis-a257515.md. No Lean proof that the number of these
paths has this g.f. was found (GitHub code search for A257515 and for generalized Motzkin paths
in Lean, the site's issues and pull requests with their bodies, the public-repository lists).
New here is only the Lean proof that the count has the entry's g.f., and with it the
recurrence for the count.
-/

namespace OMA.S_oeis_a257515_c2

open PowerSeries

/-- The steps: U = (1,1), D = (1,-1), and the level step H = (3,0) of color `c`. -/
inductive Step
  | U
  | D
  | H (c : Fin 2)
  deriving DecidableEq

/-- The length of the projection of the path on the x-axis. -/
def xLength : List Step → ℕ
  | [] => 0
  | Step.U :: p => xLength p + 1
  | Step.D :: p => xLength p + 1
  | Step.H _ :: p => xLength p + 3

/-- `IsMotzkin h p`: the steps `p`, drawn from a point at height `h`, never go below the x-axis
and end on it. A D step from height 0 would go below the axis. -/
def IsMotzkin : ℕ → List Step → Prop
  | h, [] => h = 0
  | h, Step.U :: p => IsMotzkin (h + 1) p
  | 0, Step.D :: _ => False
  | h + 1, Step.D :: p => IsMotzkin h p
  | h, Step.H _ :: p => IsMotzkin h p

/-- The heights of the level steps of `p`, drawn from a point at height `h`, in order. -/
def levelHeights : ℕ → List Step → List ℕ
  | _, [] => []
  | h, Step.U :: p => levelHeights (h + 1) p
  | h, Step.D :: p => levelHeights (h - 1) p
  | h, Step.H _ :: p => h :: levelHeights h p

/-- A257515: the number of 3-generalized 2-Motzkin paths of length n with no level steps
H = (3,0) at odd level. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {p : List Step // xLength p = n ∧ IsMotzkin 0 p ∧ ∀ x ∈ levelHeights 0 p, x % 2 = 0}

/-- The radicand of the generating function. -/
noncomputable def R : PowerSeries ℚ := 1 - 4 * X ^ 2 - 4 * X ^ 3 + 8 * X ^ 5 + 4 * X ^ 6

/-- The square root of the radicand with constant term 1: (1 + X)^(1/2) evaluated at R - 1. -/
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

/-- The entry's g.f. times x^2, in the normal form of the former edition. -/
noncomputable def G : PowerSeries ℚ := (1 - 2 * X ^ 3 - S) * (2 - 4 * X ^ 3 : PowerSeries ℚ)⁻¹

/-- The g.f. of the entry and Mathar's recurrence, for the number of paths itself. -/
theorem main :
    (∀ n : ℕ, (a n : ℚ) = coeff (n + 2) G) ∧
    (∀ n : ℕ, 8 ≤ n →
      ((n : ℚ) + 2) * (a n : ℚ) + ((n : ℚ) + 1) * (a (n - 1) : ℚ) + ((n : ℚ) + 4) * (a (n - 2) : ℚ)
        + (-8 * (n : ℚ) + 12) * (a (n - 3) : ℚ) + (-24 * (n : ℚ) + 68) * (a (n - 4) : ℚ)
        + (-12 * (n : ℚ) + 40) * (a (n - 5) : ℚ) + (12 * (n : ℚ) - 44) * (a (n - 6) : ℚ)
        + (44 * (n : ℚ) - 200) * (a (n - 7) : ℚ) + (20 * (n : ℚ) - 120) * (a (n - 8) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a257515_c2
