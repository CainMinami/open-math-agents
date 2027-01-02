-- corrects: oeis-a191796
import Mathlib

/-!
# A191796: DUU's in all left factors of Dyck paths, their g.f. and Mathar's recurrence

Source: https://oeis.org/A191796
Credit: completing edition by @pankajarm (former edition by @vivanpoddar).

**The entry.** A191796 (offset 0), Number of DUU's in all length n left factors of Dyck paths;
here U=(1,1) and D=(1,-1); data 0, 0, 0, 0, 1, 3, 9, 21, 52, ... (Emeric Deutsch). Formula
section:
  G.f.: ((1-3*z^2-z^3)*sqrt(1-4*z^2) -1+5*z^2+z^3-4*z^4)/(2*z*(1-2*z)*sqrt(1-4*z^2)).
  Conjecture: -(n+1)*(2527*n^2+15963*n-146560)*a(n) +(-2527*n^3+68000*n^2-231053*n-293120)*a(n-1)
  +2*(12635*n^3+906*n^2-429395*n+746484)*a(n-2) +4*(2527*n^3-70527*n^2+316742*n-316524)*a(n-3)
  -24*(n-5)*(2527*n^2-232*n-28664)*a(n-4)=0. - R. J. Mathar, Jun 14 2016

**The paths.** A left factor of a Dyck path of length n is a path from (0,0) with n steps
U = (1,1) and D = (1,-1) that never goes below the x-axis (it may end at any height). A DUU is
three consecutive steps D, U, U; the number of DUU's in all left factors of length n is the
number of pairs (p, i) of such a left factor p and a position i where a DUU of p starts (the data
agree: a(4) = 1 counts UDUU, the only left factor of length 4 with a DUU).

**What is stated.** A path is its list of steps. `IsLeftFactor h p` says that the steps `p`,
drawn from a point at height `h`, never go below the x-axis (a D step from height 0 is not
allowed); `DUUAt p i` says that the steps of `p` at positions i, i + 1, i + 2 (from 0) are D, U,
U. `a n` is the number of pairs (p, i) with p of length n, `IsLeftFactor 0 p` and `DUUAt p i` (a
finite set, since i < n). The theorem has two conjuncts:
(i) for every n, a(n) is the coefficient of x^(n+1) in
(1 - 7x^2 - x^3 + 12x^4 + 4x^5 + (-1 + 5x^2 + x^3 - 4x^4)S)/(2 - 4x - 8x^2 + 16x^3), S the power
series square root of 1 - 4x^2 with constant term 1 (the binomial series (1 + X)^(1/2)
evaluated at the radicand minus 1); this is x times the entry's g.f. (rationalized), the normal
form used as the definition of a(n) by the former edition (same series), so (i) says that the
count is the former edition's a(n);
(ii) Mathar's recurrence for the count for every n >= 5, the range of the former edition, its
coefficients multiplied out as there.

**Earlier edition.** The former edition (statement by @vivanpoddar; proof on main, see the
record of this pair for the pull requests) takes the g.f. as the definition of a(n) and proves
the recurrence for its coefficients. This edition keeps that recurrence (conjunct (ii)), states
it for the count of the entry's name, and adds (i), which links the count with the series.

**Earlier work.** The g.f. is in the entry (Emeric Deutsch). For the coefficients of the g.f.
(not the count), the recurrence is proved in Lean by the former edition. No Lean proof that the
number of DUU's in these left factors has this g.f. was found (GitHub code search for A191796,
oeis-a191796 and the entry's words, the site's issues and pull requests with their bodies, the
public-repository lists). New here is only the Lean proof that the count has the entry's g.f.,
and with it the recurrence for the count.
-/

namespace OMA.S_oeis_a191796_c2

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

/-- `DUUAt p i`: the steps of `p` at positions i, i + 1, i + 2 (counted from 0) are D, U, U. -/
def DUUAt (p : List Step) (i : ℕ) : Prop := (p.drop i).take 3 = [Step.D, Step.U, Step.U]

/-- A191796: the number of DUU's in all left factors of Dyck paths of length n, that is, the
number of pairs of such a left factor and a position where a DUU of it starts. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {q : List Step × ℕ // q.1.length = n ∧ IsLeftFactor 0 q.1 ∧ DUUAt q.1 q.2}

/-- The radicand of the generating function. -/
noncomputable def R : PowerSeries ℚ := 1 - 4 * X ^ 2

/-- The square root of the radicand with constant term 1: (1 + X)^(1/2) evaluated at R - 1. -/
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

/-- x times the entry's g.f., in the normal form of the former edition. -/
noncomputable def G : PowerSeries ℚ :=
  (1 - 7 * X ^ 2 - X ^ 3 + 12 * X ^ 4 + 4 * X ^ 5 + (-1 + 5 * X ^ 2 + X ^ 3 - 4 * X ^ 4) * S)
    * (2 - 4 * X - 8 * X ^ 2 + 16 * X ^ 3 : PowerSeries ℚ)⁻¹

/-- The g.f. of the entry and Mathar's recurrence, for the number of DUU's itself. -/
theorem main :
    (∀ n : ℕ, (a n : ℚ) = coeff (n + 1) G) ∧
    (∀ n : ℕ, 5 ≤ n →
      (-2527 * (n : ℚ) ^ 3 - 18490 * (n : ℚ) ^ 2 + 130597 * (n : ℚ) + 146560) * (a n : ℚ)
        + (-2527 * (n : ℚ) ^ 3 + 68000 * (n : ℚ) ^ 2 - 231053 * (n : ℚ) - 293120) * (a (n - 1) : ℚ)
        + (25270 * (n : ℚ) ^ 3 + 1812 * (n : ℚ) ^ 2 - 858790 * (n : ℚ) + 1492968) * (a (n - 2) : ℚ)
        + (10108 * (n : ℚ) ^ 3 - 282108 * (n : ℚ) ^ 2 + 1266968 * (n : ℚ) - 1266096)
          * (a (n - 3) : ℚ)
        + (-60648 * (n : ℚ) ^ 3 + 308808 * (n : ℚ) ^ 2 + 660096 * (n : ℚ) - 3439680)
          * (a (n - 4) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a191796_c2
