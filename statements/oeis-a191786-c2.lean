-- corrects: oeis-a191786
import Mathlib

/-!
# A191786: left factors of Dyck paths with no triple-rises, their g.f. and Mathar's recurrence

Source: https://oeis.org/A191786
Credit: completing edition by @pankajarm (former edition by @vivanpoddar).

**The entry.** A191786 (offset 0), Number of length n left factors of Dyck paths having no
triple-rises (triple-rise = three consecutive (1,1)-steps); data 1, 1, 2, 2, 4, 5, 9, 12, 22, ...
(Emeric Deutsch). Formula section:
  G.f.: 2*(1+z+z^2)/(1-z^2-2*z^3+sqrt(1-2*z^2-3*z^4)).
  Conjecture: -(n+3)*(13*n-70)*a(n) +(-13*n^2+19*n-102)*a(n-1) +(65*n^2-221*n-516)*a(n-2)
  +(65*n^2-197*n+288)*a(n-3) -(n+6)*(13*n-97)*a(n-4) +3*(-13*n^2+35*n-70)*a(n-5)
  +(-169*n^2+1201*n-2208)*a(n-6) -9*(13*n-40)*(n-5)*a(n-7) -6*(13*n-25)*(n-6)*a(n-8)=0.
  - R. J. Mathar, Jun 14 2016

**The paths.** A left factor of a Dyck path of length n is a path from (0,0) with n steps
U = (1,1) and D = (1,-1) that never goes below the x-axis (it may end at any height). A
triple-rise is three consecutive U steps (the data agree: a(3) = 2 counts UDU and UUD, not UUU).

**What is stated.** A path is its list of steps. `IsLeftFactor h p` says that the steps `p`,
drawn from a point at height `h`, never go below the x-axis (a D step from height 0 is not
allowed); `NoUUU p` says that no three consecutive steps of `p` are U. `a n` is the number of
lists `p` of length n with `IsLeftFactor 0 p` and `NoUUU p` (a finite set). The theorem has two
conjuncts:
(i) for every n, a(n) is the coefficient of x^(n+3) in
(-1 - x + 3x^3 + 3x^4 + 2x^5 + (1 + x + x^2)S)/(2 - 2x - 2x^2 - 2x^3), S the power series square
root of 1 - 2x^2 - 3x^4 with constant term 1 (the binomial series (1 + X)^(1/2) evaluated at the
radicand minus 1); this is x^3 times the entry's g.f. (rationalized), the normal form used as the
definition of a(n) by the former edition (same series), so (i) says that the count is the former
edition's a(n);
(ii) Mathar's recurrence for the count for every n >= 8, the range of the former edition, its
coefficients multiplied out as there.

**Earlier edition.** The former edition (statement by @vivanpoddar, site PR 19165; proof by
@ivillar, site PR 24546, shortened by @eltociear in PR 38136, by @kristianstoyl in PR 58231
and in @Ixionnyu's batch PR 384425) takes the g.f. as the definition of a(n) and proves
the recurrence for its coefficients. This edition keeps that recurrence (conjunct (ii)), states
it for the count of the entry's name, and adds (i), which links the count with the series.

**Earlier work.** The g.f. is in the entry (Emeric Deutsch). For the coefficients of the g.f.
(not the count), the recurrence is proved in Lean by the former edition. No Lean proof that the
number of these left factors has this g.f. was found (GitHub code search for A191786,
oeis-a191786 and the entry's words, the site's issues and pull requests with their bodies, the
public-repository lists). New here is only the Lean proof that the count has the entry's g.f.,
and with it the recurrence for the count.
-/

namespace OMA.S_oeis_a191786_c2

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

/-- `NoUUU p`: no three consecutive steps of `p` are U (no triple-rise). -/
def NoUUU : List Step → Prop
  | Step.U :: Step.U :: Step.U :: _ => False
  | [] => True
  | _ :: p => NoUUU p

/-- A191786: the number of left factors of Dyck paths of length n with no triple-rises. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {p : List Step // p.length = n ∧ IsLeftFactor 0 p ∧ NoUUU p}

/-- The radicand of the generating function. -/
noncomputable def R : PowerSeries ℚ := 1 - 2 * X ^ 2 - 3 * X ^ 4

/-- The square root of the radicand with constant term 1: (1 + X)^(1/2) evaluated at R - 1. -/
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

/-- x^3 times the entry's g.f., in the normal form of the former edition. -/
noncomputable def G : PowerSeries ℚ :=
  (-1 - X + 3 * X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5 + (1 + X + X ^ 2) * S)
    * (2 - 2 * X - 2 * X ^ 2 - 2 * X ^ 3 : PowerSeries ℚ)⁻¹

/-- The g.f. of the entry and Mathar's recurrence, for the number of left factors itself. -/
theorem main :
    (∀ n : ℕ, (a n : ℚ) = coeff (n + 3) G) ∧
    (∀ n : ℕ, 8 ≤ n →
      (-13 * (n : ℚ) ^ 2 + 31 * (n : ℚ) + 210) * (a n : ℚ)
        + (-13 * (n : ℚ) ^ 2 + 19 * (n : ℚ) - 102) * (a (n - 1) : ℚ)
        + (65 * (n : ℚ) ^ 2 - 221 * (n : ℚ) - 516) * (a (n - 2) : ℚ)
        + (65 * (n : ℚ) ^ 2 - 197 * (n : ℚ) + 288) * (a (n - 3) : ℚ)
        + (-13 * (n : ℚ) ^ 2 + 19 * (n : ℚ) + 582) * (a (n - 4) : ℚ)
        + (-39 * (n : ℚ) ^ 2 + 105 * (n : ℚ) - 210) * (a (n - 5) : ℚ)
        + (-169 * (n : ℚ) ^ 2 + 1201 * (n : ℚ) - 2208) * (a (n - 6) : ℚ)
        + (-117 * (n : ℚ) ^ 2 + 945 * (n : ℚ) - 1800) * (a (n - 7) : ℚ)
        + (-78 * (n : ℚ) ^ 2 + 618 * (n : ℚ) - 900) * (a (n - 8) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a191786_c2
