-- corrects: oeis-a191782
import Mathlib

/-!
# A191782: first ascents in all left factors of Dyck paths, their g.f. and Mathar's recurrence

Source: https://oeis.org/A191782
Credit: completing edition by @pankajarm (former edition by @ivillar).

**The entry.** A191782 (offset 1), Sum of the lengths of the first ascents in all n-length left
factors of Dyck paths; data 1, 3, 6, 13, 24, 49, 90, 181, 335, ... (Emeric Deutsch). Formula
section:
  G.f.: z*c*(1+z*c^2)/((1-z)*(1-z*c)), where c = (1-sqrt(1 -4*z^2)) / (2*z^2).
  Conjecture: -(n+3)*(6*n-17)*a(n) +2*(6*n^2-2*n-57)*a(n-1) +3*(6*n^2-17*n+27)*a(n-2)
  -2*(2*n-3)*(12*n-25)*a(n-3) +4*(6*n-11)*(n-3)*a(n-4)=0. - R. J. Mathar, Jun 14 2016

**The paths.** A left factor of a Dyck path of length n is a path from (0,0) with n steps
U = (1,1) and D = (1,-1) that never goes below the x-axis (it may end at any height). Its first
ascent is its maximal initial run of U steps (empty for the empty path). The sum of the lengths of
the first ascents of all left factors of length n is the number of pairs (p, i) of such a left
factor p and a number i below the length of the first ascent of p (the data agree: a(1) = 1 from
U, a(2) = 3 from UU and UD).

**What is stated.** A path is its list of steps. `IsLeftFactor h p` says that the steps `p`,
drawn from a point at height `h`, never go below the x-axis (a D step from height 0 is not
allowed); `firstAscent p` is the number of U steps before the first D step of `p` (all of them if
there is no D). `a n` is the number of pairs (p, i) with p of length n, `IsLeftFactor 0 p` and
i < `firstAscent p` (a finite set). The value a(0) = 0 (the empty path) is outside the entry's
offset and harmless. The theorem has two conjuncts:
(i) for every n, a(n) is the coefficient of x^(n+6) in
(-x^3 + x^4 + 3x^5 - 3x^6 + 2x^7 + (x^3 - x^4 - x^5 + x^6)S)/(2 - 6x + 4x^2), S the power series
square root of 1 - 4x^2 with constant term 1 (the binomial series (1 + X)^(1/2) evaluated at the
radicand minus 1); this is x^6 times the entry's g.f. (rationalized), the normal form used as the
definition of a(n) by the former edition (same series), so (i) says that the count is the former
edition's a(n);
(ii) Mathar's recurrence for the count for every n >= 5, the range of the former edition, its
coefficients multiplied out as there.

**Earlier edition.** The former edition (statement by @ivillar; proof on main, see the record of
this pair for the pull requests) takes the g.f. as the definition of a(n) and proves the
recurrence for its coefficients. This edition keeps that recurrence (conjunct (ii)), states it for
the count of the entry's name, and adds (i), which links the count with the series.

**Earlier work.** The g.f. is in the entry (Emeric Deutsch). For the coefficients of the g.f.
(not the count), the recurrence is proved in Lean by the former edition. No Lean proof that the
sum of the first ascents of these left factors has this g.f. was found (GitHub code search for
A191782, oeis-a191782 and the entry's words, the site's issues and pull requests with their
bodies, the public-repository lists). New here is only the Lean proof that the count has the
entry's g.f., and with it the recurrence for the count.
-/

namespace OMA.S_oeis_a191782_c2

open PowerSeries

/-- The steps of a Dyck path: U = (1,1), D = (1,-1). -/
inductive Step
  | U
  | D
  deriving DecidableEq

/-- `IsLeftFactor h p`: the steps `p`, drawn from a point at height `h`, never go below the
x-axis. A D step from height 0 would go below the axis. -/
def IsLeftFactor : ℕ → List Step → Prop
  | _, [] => True
  | h, Step.U :: p => IsLeftFactor (h + 1) p
  | 0, Step.D :: _ => False
  | h + 1, Step.D :: p => IsLeftFactor h p

/-- The length of the first ascent: the number of U steps before the first D step. -/
def firstAscent : List Step → ℕ
  | Step.U :: p => firstAscent p + 1
  | _ => 0

/-- A191782: the sum of the lengths of the first ascents in all left factors of Dyck paths of
length n, that is, the number of pairs of such a left factor p and a number i < firstAscent p. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {q : List Step × ℕ // q.1.length = n ∧ IsLeftFactor 0 q.1 ∧ q.2 < firstAscent q.1}

/-- The radicand of the generating function. -/
noncomputable def R : PowerSeries ℚ := 1 - 4 * X ^ 2

/-- The square root of the radicand with constant term 1: (1 + X)^(1/2) evaluated at R - 1. -/
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

/-- x^6 times the entry's g.f., in the normal form of the former edition. -/
noncomputable def G : PowerSeries ℚ :=
  (-X ^ 3 + X ^ 4 + 3 * X ^ 5 - 3 * X ^ 6 + 2 * X ^ 7 + (X ^ 3 - X ^ 4 - X ^ 5 + X ^ 6) * S)
    * (2 - 6 * X + 4 * X ^ 2 : PowerSeries ℚ)⁻¹

/-- The g.f. of the entry and Mathar's recurrence, for the sum of the first ascents itself. -/
theorem main :
    (∀ n : ℕ, (a n : ℚ) = coeff (n + 6) G) ∧
    (∀ n : ℕ, 5 ≤ n →
      (-6 * (n : ℚ) ^ 2 - (n : ℚ) + 51) * (a n : ℚ)
        + (12 * (n : ℚ) ^ 2 - 4 * (n : ℚ) - 114) * (a (n - 1) : ℚ)
        + (18 * (n : ℚ) ^ 2 - 51 * (n : ℚ) + 81) * (a (n - 2) : ℚ)
        + (-48 * (n : ℚ) ^ 2 + 172 * (n : ℚ) - 150) * (a (n - 3) : ℚ)
        + (24 * (n : ℚ) ^ 2 - 116 * (n : ℚ) + 132) * (a (n - 4) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a191782_c2
