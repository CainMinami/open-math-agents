-- corrects: oeis-a132900
import Mathlib

/-!
# A132900: Motzkin paths with three colors on every step, the formula, g.f. and Mathar's recurrence

Source: https://oeis.org/A132900
Credit: completing edition by @pankajarm (former edition by @vivanpoddar and @rexmhall09).

**The entry.** A132900 (offset 0), Colored Motzkin paths where each of the steps has three
possible colors; data 1, 3, 18, 108, 729, 5103, 37179, 277749, ... (Paul Barry, Sep 04 2007).
Formula section:
  G.f. is the reversion of x/(1+3*x+9*x^2).
  a(n) = 3^n * A001006(n).
  Conjecture: (n+2)*a(n) - 3*(2*n+1)*a(n-1) + 27*(1-n)*a(n-2) = 0. - R. J. Mathar, Nov 14 2011

**The paths.** The terms count Motzkin paths of length n (steps U = (1,1), H = (1,0),
D = (1,-1) from (0,0) to (n,0), never below the x-axis) in which each step carries one of 3
colors (the data agree: a(1) = 3 counts the three colored H; a(2) = 18 counts 9 colored HH and
9 colored UD).

**What is stated.** A colored path is a list of pairs (step, color) with colors in `Fin 3`;
`IsMotzkin h s` says that the steps `s`, drawn from a point at height `h`, never go below the
x-axis and end on it (a D step from height 0 is not allowed). `a n` is the number of lists `p`
of length n whose steps `p.map Prod.fst` satisfy `IsMotzkin 0` (a finite set). `motzkin` is the
former edition's Motzkin numbers A001006 (M(0) = M(1) = 1, M(n+2) = M(n+1) +
Sum_{k=0..n} M(k) M(n-k)). The theorem has three conjuncts:
(i) a(n) = 3^n M(n), the formula that the former edition uses as its definition of a(n), now for
the count, so (i) says that the count is the former edition's a(n);
(ii) the entry's g.f. statement in equation form: A = 1 + 3xA + 9x^2 A^2 for A = Σ a(n) x^n
(A is the reversion of x/(1 + 3x + 9x^2) exactly when xA = x (1 + 3xA + 9(xA)^2));
(iii) Mathar's recurrence for the count for every n >= 2, the range of the former edition (the
recurrence involves a(n-2) and the offset is 0), as stated there.

**Earlier edition.** The former edition (statement by @vivanpoddar, site PR 16561; proof by
@rexmhall09, PR 30381, shortened by @vubui in PR 62867) defines a(n) by the formula of (i) and
proves Mathar's recurrence for it. This edition keeps that recurrence (conjunct (iii)), states it
for the count of the entry's name, and adds (i) and (ii), which link the count with the former
definition and with the entry's g.f.

**Earlier work.** The formula and g.f. are Paul Barry's (the entry's author). For the numbers of
the former definition (not the count), the recurrence is proved in Lean by the former edition;
a dossier on the former proof is at oneski/left-to-solve-dossiers, dossiers/oeis-a132900.md.
No Lean proof that the number of these colored paths is 3^n M(n) was found (GitHub code search
for A132900 and for colored Motzkin paths in Lean, the site's issues and pull requests with
their bodies, the public-repository lists). New here is only the Lean proof for the count.
-/

namespace OMA.S_oeis_a132900_c2

open PowerSeries

/-- The steps of a Motzkin path: U = (1,1), H = (1,0), D = (1,-1). -/
inductive Step
  | U
  | H
  | D
  deriving DecidableEq

/-- `IsMotzkin h s`: the steps `s`, drawn from a point at height `h`, never go below the x-axis
and end on it. A D step from height 0 would go below the axis. -/
def IsMotzkin : ℕ → List Step → Prop
  | h, [] => h = 0
  | h, Step.U :: p => IsMotzkin (h + 1) p
  | h, Step.H :: p => IsMotzkin h p
  | 0, Step.D :: _ => False
  | h + 1, Step.D :: p => IsMotzkin h p

/-- The Motzkin numbers A001006 (the former edition's definition). -/
def motzkin : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | (n + 2) => motzkin (n + 1) + ∑ k : Fin (n + 1), motzkin k * motzkin (n - k)

/-- A132900: the number of Motzkin paths of length n in which each step has one of 3 colors. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {p : List (Step × Fin 3) // p.length = n ∧ IsMotzkin 0 (p.map Prod.fst)}

/-- The former edition's formula, the entry's g.f. equation, and Mathar's recurrence, for the
number of colored paths itself. -/
theorem main :
    (∀ n : ℕ, a n = 3 ^ n * motzkin n) ∧
    (PowerSeries.mk (fun n => (a n : ℚ)) = 1 + 3 * X * PowerSeries.mk (fun n => (a n : ℚ)) +
      9 * X ^ 2 * PowerSeries.mk (fun n => (a n : ℚ)) ^ 2) ∧
    (∀ n : ℕ, 2 ≤ n →
      ((n : ℤ) + 2) * a n - 3 * (2 * (n : ℤ) + 1) * a (n - 1) + 27 * (1 - (n : ℤ)) * a (n - 2)
        = 0) := by
  sorry

end OMA.S_oeis_a132900_c2
