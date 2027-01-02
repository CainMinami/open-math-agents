-- corrects: oeis-a257178
import Mathlib

/-!
# A257178: 3-Motzkin paths with no level steps at odd level, their g.f. and Mathar's recurrence

Source: https://oeis.org/A257178
Credit: completing edition by @pankajarm (former edition by @vivanpoddar).

**The entry.** A257178 (offset 0), Number of 3-Motzkin paths of length n with no level steps at odd
level; data 1, 3, 10, 33, 110, 369, 1247, 4245, 14558, 50295, ... Formula section:
  G.f.: (1-3*z-sqrt((1-3*z)*(1-3*z-4*z^2)))/(2*z^2*(1-3*z)).
  G.f. A(x) satisfies: A(x) = 1/(1 - 3*x) + x^2 * A(x)^2. - Ilya Gutkovskiy, Jun 30 2020
  Conjecture: (n+2)*a(n) +6*(-n-1)*a(n-1) +(5*n+4)*a(n-2) +6*(2*n-3)*a(n-3)=0. - R. J.
  Mathar, Sep 24 2016

**3-Motzkin paths.** A 3-Motzkin path of length n is a Motzkin path (steps U = (1,1),
H = (1,0), D = (1,-1), from (0,0) to (n,0), never below the x-axis) whose level steps come in
3 colors; a level step is at level j when it runs along the line y = j (the data agree:
a(1) = 3 counts the three colored level steps on the axis; a(2) = 10 = 9 + 1, UD included).

**What is stated.** A path is its list of steps (`Step.H c` is the level step of color
`c : Fin 3`). `IsMotzkin h p` says that the steps `p`, drawn from a point at height `h`, never go
below the x-axis and end on it (a D step from height 0 is not allowed); `levelHeights h p` lists
the heights of the level steps of `p` drawn from height `h`. `a n` is the number of lists `p` of
length n with `IsMotzkin 0 p` whose level steps all have even heights (a finite set). The
theorem has three conjuncts:
(i) is the recursion a(0) = 1, a(1) = 3, a(n+2) = 3^(n+2) + Sum_{k=0..n} a(k) a(n-k) that the former edition uses as its
definition of a(n) (it is the entry's formula A(x) = 1/(1 - 3x) + x^2 A(x)^2 read coefficientwise), now for the count, so (i) says that the
count is the former edition's a(n);
(ii) the entry's g.f.: 2x^2(1 - 3x) (Σ a(n) x^n) = 1 - 3x - S, S the power series square root of
(1 - 3x)(1 - 3x - 4x^2) with constant term 1 (the binomial series (1 + X)^(1/2) evaluated at the
radicand minus 1), which is the entry's g.f. with the denominator cleared;
(iii) Mathar's recurrence for the count for every n >= 3, the range of the former edition (the
recurrence involves a(n-3) and the offset is 0), as stated there.

**Earlier edition.** The former edition (statement by @vivanpoddar, site PR 16738; proof: the proof file on main)
defines a(n) by the recursion of (i) and proves Mathar's recurrence for it. This edition keeps
that recurrence (conjunct (iii)), states it for the count of the entry's name, and adds (i) and
(ii), which link the count with the former definition and with the entry's g.f.

**Earlier work.** The g.f. is José Luis Ramírez Ramírez's (the entry's author). For the numbers of
the former definition (not the count), the recurrence is proved in Lean by the former edition
and was decided true by computer algebra in the isitsolved journal, iis:2611.00219
(noted for this family in site issue 317344 by @Cameron-Lyons); a dossier on the former proof is at oneski/left-to-solve-dossiers, dossiers/oeis-a257178.md.
No Lean proof that the number of 3-Motzkin paths with no level steps at odd level satisfies
the recursion or has this g.f. was found (GitHub code search for A257178 and for 3-Motzkin paths in
Lean, the site's issues and pull requests with their bodies, the public-repository lists). New
here is only the Lean proof for the count.
-/

namespace OMA.S_oeis_a257178_c2

open PowerSeries

/-- The steps of a 3-Motzkin path: U = (1,1), H = (1,0) of color `c`, D = (1,-1). -/
inductive Step
  | U
  | H (c : Fin 3)
  | D
  deriving DecidableEq

/-- `IsMotzkin h p`: the steps `p`, drawn from a point at height `h`, never go below the x-axis
and end on it. A D step from height 0 would go below the axis. -/
def IsMotzkin : ℕ → List Step → Prop
  | h, [] => h = 0
  | h, Step.U :: p => IsMotzkin (h + 1) p
  | h, Step.H _ :: p => IsMotzkin h p
  | 0, Step.D :: _ => False
  | h + 1, Step.D :: p => IsMotzkin h p

/-- The heights of the level steps of `p`, drawn from a point at height `h`, in order. -/
def levelHeights : ℕ → List Step → List ℕ
  | _, [] => []
  | h, Step.U :: p => levelHeights (h + 1) p
  | h, Step.H _ :: p => h :: levelHeights h p
  | h, Step.D :: p => levelHeights (h - 1) p

/-- A257178: the number of 3-Motzkin paths of length n with no level steps at odd level. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {p : List Step // p.length = n ∧ IsMotzkin 0 p ∧ ∀ x ∈ levelHeights 0 p, x % 2 = 0}

/-- The radicand of the generating function. -/
noncomputable def R : PowerSeries ℚ := (1 - 3 * X) * (1 - 3 * X - 4 * X ^ 2)

/-- The square root of the radicand with constant term 1: (1 + X)^(1/2) evaluated at R - 1. -/
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

/-- The recursion of the former edition, the entry's g.f., and Mathar's recurrence, for the
number of paths itself. -/
theorem main :
    (a 0 = 1 ∧ a 1 = 3 ∧ ∀ n : ℕ, a (n + 2) = 3 ^ (n + 2) + ∑ k : Fin (n + 1), a k * a (n - k)) ∧
    (2 * X ^ 2 * (1 - 3 * X) * PowerSeries.mk (fun n => (a n : ℚ)) = 1 - 3 * X - S) ∧
    (∀ n : ℕ, 3 ≤ n →
      ((n : ℤ) + 2) * (a n : ℤ) + 6 * (-(n : ℤ) - 1) * (a (n - 1) : ℤ)
        + (5 * (n : ℤ) + 4) * (a (n - 2) : ℤ) + 6 * (2 * (n : ℤ) - 3) * (a (n - 3) : ℤ) = 0) := by
  sorry

end OMA.S_oeis_a257178_c2
