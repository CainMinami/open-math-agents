-- corrects: oeis-a152225
import Mathlib

/-!
# A152225: Dyck paths with no peaks at height 0 (mod 3) and no valleys at height 2 (mod 3)

Source: https://oeis.org/A152225
Credit: completing edition by @pankajarm (former edition by @vivanpoddar).

**The entry.** A152225 (offset 0), Number of Dyck paths of semilength n with no peaks at height
0 (mod 3) and no valleys at height 2 (mod 3); data 1, 1, 2, 4, 9, 22, 56, 146, 388, ... (Majun,
Nov 29 2008). Formula section:
  G.f.: (1 - 2*x + 2*x^2 - sqrt(1 - 4*x + 4*x^2 - 4*x^3))/(2*x^2).
  Conjecture: (n+2)*a(n) - 2*(2*n+1)*a(n-1) + 4*(n-1)*a(n-2) + 2*(5-2*n)*a(n-3)=0. - R. J.
  Mathar, Aug 14 2012

**The paths.** A Dyck path of semilength n goes from (0,0) to (2n,0) with steps U = (1,1) and
D = (1,-1) and never below the x-axis. A peak is a U step directly followed by a D step, at the
height of its top; a valley is a D step directly followed by a U step, at the height of its
bottom (the data agree: a(3) = 4 counts the five paths but UUUDDD, whose peak is at height 3).

**What is stated.** A path is its list of steps. `IsDyck h p` says that the steps `p`, drawn from
a point at height `h`, never go below the x-axis and end on it (a D step from height 0 is not
allowed); `NoBad h p` says that, drawn from height `h`, `p` has no peak at a height divisible by
3 and no valley at a height that is 2 modulo 3. `a n` is the number of lists `p` of length 2n
with `IsDyck 0 p` and `NoBad 0 p` (a finite set). The theorem has two conjuncts:
(i) for every n, a(n) is the coefficient of x^(n+2) in (1 - 2x + 2x^2 - S)/2, S the power series
square root of 1 - 4x + 4x^2 - 4x^3 with constant term 1 (the binomial series (1 + X)^(1/2)
evaluated at the radicand minus 1); this is x^2 times the entry's g.f., the normal form used as
the definition of a(n) by the former edition (same series), so (i) says that the count is the
former edition's a(n);
(ii) Mathar's recurrence for the count for every n >= 4, the range of the former edition, its
coefficients multiplied out as there.

**Earlier edition.** The former edition (statement by @vivanpoddar, site PR 18499; proof by
@bepolabs, site PR 114174, shortened by @jacksundaynature in PR 132333, by @vavo in PR 211339
and in @Ixionnyu's batch PR 384425) takes the g.f. as the definition of a(n) and proves the
recurrence for its coefficients. This edition keeps that recurrence (conjunct (ii)), states
it for the count of the entry's name, and adds (i), which links the count with the series.

**Earlier work.** The g.f. is in the entry; Dyck paths with peak- and valley-avoiding sets are
counted by S.-C. Liu, J. Ma and Y.-N. Yeh, Stud. Appl. Math. 121 (2008) 263-289 (cited in the
entry), and R. Israel notes that the recurrence follows from a differential equation of the g.f.
(Jan 09 2018, in the entry). For the coefficients of the g.f. (not the count), the recurrence is
proved in Lean by the former edition. No Lean proof that the number of these paths has this g.f.
was found (GitHub code search for A152225, oeis-a152225 and the entry's words, the site's issues
and pull requests with their bodies, the public-repository lists). New here is only the Lean
proof that the count has the entry's g.f., and with it the recurrence for the count.
-/

namespace OMA.S_oeis_a152225_c2

open PowerSeries

/-- The steps of a Dyck path: U = (1,1), D = (1,-1). -/
inductive Step
  | U
  | D
  deriving DecidableEq

/-- `IsDyck h p`: the steps `p`, drawn from a point at height `h`, never go below the x-axis and
end on it. A D step from height 0 would go below the axis. -/
def IsDyck : ℕ → List Step → Prop
  | h, [] => h = 0
  | h, Step.U :: p => IsDyck (h + 1) p
  | 0, Step.D :: _ => False
  | h + 1, Step.D :: p => IsDyck h p

/-- `NoBad h p`: drawn from height `h`, no U step of `p` directly followed by a D step (a peak)
reaches a height divisible by 3, and no D step directly followed by a U step (a valley) reaches
a height that is 2 modulo 3. -/
def NoBad : ℕ → List Step → Prop
  | h, Step.U :: Step.D :: p => (h + 1) % 3 ≠ 0 ∧ NoBad (h + 1) (Step.D :: p)
  | h, Step.D :: Step.U :: p => (h - 1) % 3 ≠ 2 ∧ NoBad (h - 1) (Step.U :: p)
  | _, [] => True
  | h, Step.U :: p => NoBad (h + 1) p
  | h, Step.D :: p => NoBad (h - 1) p

/-- A152225: the number of Dyck paths of semilength n with no peaks at height 0 (mod 3) and no
valleys at height 2 (mod 3). -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {p : List Step // p.length = 2 * n ∧ IsDyck 0 p ∧ NoBad 0 p}

/-- The radicand of the generating function. -/
noncomputable def R : PowerSeries ℚ := 1 - 4 * X + 4 * X ^ 2 - 4 * X ^ 3

/-- The square root of the radicand with constant term 1: (1 + X)^(1/2) evaluated at R - 1. -/
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

/-- x^2 times the entry's g.f., in the normal form of the former edition. -/
noncomputable def G : PowerSeries ℚ := (1 - 2 * X + 2 * X ^ 2 - S) * (2 : PowerSeries ℚ)⁻¹

/-- The g.f. of the entry and Mathar's recurrence, for the number of paths itself. -/
theorem main :
    (∀ n : ℕ, (a n : ℚ) = coeff (n + 2) G) ∧
    (∀ n : ℕ, 4 ≤ n →
      ((n : ℚ) + 2) * (a n : ℚ) + (-4 * (n : ℚ) - 2) * (a (n - 1) : ℚ)
        + (4 * (n : ℚ) - 4) * (a (n - 2) : ℚ) + (-4 * (n : ℚ) + 10) * (a (n - 3) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a152225_c2
