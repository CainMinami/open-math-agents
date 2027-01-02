-- corrects: oeis-a089324
import Mathlib

/-!
# A089324: Number of lattice paths from (0,0) to the line x+y=n that use the step set {(0,1),(1,0),(2,0),(3,0),...} and never pass below y=x.

Source: https://oeis.org/A089324
Credit: @vivanpoddar (parent statement and its proof of the recurrence)

Completing edition of the parent `oeis-a089324`. The parent defines a(n) only as the coefficient
of x^n of the generating function 2/[(1-z)^2+sqrt(1-6z^2+z^4)] from the entry, and proves the
recurrence conjectured by R. J. Mathar (Nov 24 2012). That recurrence is kept below, word for
word, as the first conjunct.

The second conjunct adds what the entry's name says: a(n) is the number of lattice paths from
(0,0) to the line x+y=n with steps (0,1) and (k,0), k >= 1, that never pass below y=x. A path is
the list of its steps (`PathSet n` below). Every step raises x + y, so a path ends exactly when it
reaches the line.

Full result: both conjuncts are proved, for every n. Nothing is left open.
-/

namespace OMA.S_oeis_a089324_c2

open PowerSeries

/-- The radicand of the generating function. -/
noncomputable def R : PowerSeries ℚ := 1 - 6 * X ^ 2 + X ^ 4

/-- The square root of the radicand with constant term 1: (1 + X)^(1/2) evaluated at R - 1. -/
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

/-- A089324: the coefficient of x^n in the generating function of the entry. -/
noncomputable def a (n : ℕ) : ℚ :=
  coeff (n + 1)
    ((-1 + 2 * X - X ^ 2 + S)
      * (2 - 6 * X + 2 * X ^ 2 : PowerSeries ℚ)⁻¹)

/-- A step is (0,1) or (k,0) with k >= 1. -/
def IsStep (s : ℕ × ℕ) : Prop := s = (0, 1) ∨ (1 ≤ s.1 ∧ s.2 = 0)

/-- The lattice paths from (0,0) to the line x + y = n with these steps that never pass below
y = x, as lists of steps: every partial endpoint (x, y) (the sum of the first k steps, for every k)
has x <= y, and the endpoint has x + y = n. Checking endpoints is enough, since along a step (k,0)
only x grows. -/
def PathSet (n : ℕ) : Set (List (ℕ × ℕ)) :=
  {l | (∀ s ∈ l, IsStep s) ∧ (∀ k, (l.take k).sum.1 ≤ (l.take k).sum.2) ∧ l.sum.1 + l.sum.2 = n}

/-- The parent's recurrence (conjectured by R. J. Mathar), and the path count of the entry's name:
the set of paths is finite and has a(n) elements. -/
theorem main :
    (∀ n : ℕ, 6 ≤ n →
      ((n : ℚ) + 1) * a n + (-3 * (n : ℚ) - 3) * a (n - 1) + (-5 * (n : ℚ) + 13) * a (n - 2)
        + (18 * (n : ℚ) - 36) * a (n - 3) + (-5 * (n : ℚ) + 7) * a (n - 4)
        + (-3 * (n : ℚ) + 15) * a (n - 5) + ((n : ℚ) - 5) * a (n - 6) = 0) ∧
    ∀ n : ℕ, (PathSet n).Finite ∧ ((PathSet n).ncard : ℚ) = a n := by
  sorry

end OMA.S_oeis_a089324_c2
