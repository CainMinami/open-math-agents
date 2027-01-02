-- corrects: oeis-a143954
import Mathlib

/-!
# A143954: the peaks in the peak plateaux of all Dyck paths, their g.f. and Mathar's recurrence

Source: https://oeis.org/A143954
Credit: completing edition by @pankajarm (former edition by @vivanpoddar).

**The entry.** A143954 (offset 0), Number of peaks in the peak plateaux of all Dyck paths of
semilength n; data 0, 0, 1, 5, 19, 68, 243, 880, 3233, ... (Emeric Deutsch). Comment: A peak
plateau is a run of consecutive peaks that is preceded by an upstep and followed by a down step; a
peak consists of an upstep followed by a downstep. Formula section:
  G.f.: z^2*C/[(1-z)^2*sqrt(1-4z)], where C = [1-sqrt(1-4z)]/(2z) is the Catalan function.
  Conjecture: (-n+1)*a(n) +2*(3*n-4)*a(n-1) +(-9*n+13)*a(n-2) +2*(2*n-3)*a(n-3)=0.
  - R. J. Mathar, Jun 16 2016

**The paths.** A Dyck path of semilength n is a list of n U steps and n D steps whose height
(U adds 1, D subtracts 1) starts at 0, is never negative and ends at 0. A peak plateau is thus a
factor U (UD)^k D with k >= 1 (k consecutive peaks, the step before them U, the step after them
D); such a run of peaks cannot be made longer, since the steps around it are U and D. So a peak
in a peak plateau is the same as a way of writing the path as
  A ++ U :: (UD)^i ++ U D ++ (UD)^j ++ D :: B,
the marked U D being the (i + 1)-th of the k = i + 1 + j peaks of the plateau U (UD)^k D that
follows A: different ways give different (plateau, peak) pairs, and every peak of every peak
plateau arises so. The number of peaks in the peak plateaux of all Dyck paths of semilength n is
the number of quadruples (A, B, i, j) for which that list is a Dyck path of length 2n.

**What is stated.** `IsDyck h p` says that the steps `p`, drawn from a point at height `h`,
never go below the x-axis and end on it; `peaks k` is the list U D U D ... U D of k peaks;
`marked A B i j` is the list A ++ U :: (peaks i ++ U :: D :: peaks j ++ D :: B). `a n` is the
number of pairs ((A, B), (i, j)) for which `marked A B i j` has length 2n and `IsDyck 0` holds
(a finite set: A and B are at most 2n long and i, j at most n). The theorem has two conjuncts:
(i) for every n, a(n) is the coefficient of x^n in the entry's g.f. x^2 C/((1 - x)^2 S), C the
Catalan series (1 - S)/(2x), S the power series square root of 1 - 4x with constant term 1 (the
binomial series (1 + X)^(1/2) evaluated at the radicand minus 1), its inverse taken in the power
series ring; (1 - S)/2 has constant term 0, and its division by x is the shift of the index by
one in `Cat`;
(ii) Mathar's recurrence for the count for every n >= 3, the range of the former edition, its
coefficients multiplied out as there.

**Earlier edition.** The former edition (statement by @vivanpoddar; proof on main, see the record
of this pair) takes the g.f., in the normal form (4x^2 - x + x S)/(2 - 12x + 18x^2 - 8x^3), as the
definition of a(n) and proves the recurrence for its coefficients. This edition keeps that
recurrence (conjunct (ii)), states it for the count of the entry's name, and adds (i), which links
the count with the series.

**Earlier work.** The g.f. is in the entry (Emeric Deutsch), as is the sum formula
a(n) = Sum_{k=1..n-1} A079309(k) (Doug Bell, 2015). For the coefficients of the g.f. (not the
count), the recurrence is proved in Lean by the former edition. No Lean proof that the peaks in
the peak plateaux of Dyck paths have this g.f. was found (the entry's links, the site's review
files, the public Lean libraries we check, the lists of other pairs). New here is only the Lean
proof that the count has the entry's g.f., and with it the recurrence for the count.
-/

namespace OMA.S_oeis_a143954_c2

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

/-- `peaks k`: k consecutive peaks U D U D ... U D. -/
def peaks : ℕ → List Step
  | 0 => []
  | k + 1 => Step.U :: Step.D :: peaks k

/-- `marked A B i j`: the path A, then a peak plateau U (UD)^(i+1+j) D whose (i+1)-th peak is
marked, then B. -/
def marked (A B : List Step) (i j : ℕ) : List Step :=
  A ++ Step.U :: (peaks i ++ Step.U :: Step.D :: peaks j ++ Step.D :: B)

/-- A143954: the number of peaks in the peak plateaux of all Dyck paths of semilength n, that is,
the number of ways of marking a peak of a peak plateau in such a path. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {q : (List Step × List Step) × (ℕ × ℕ) //
    (marked q.1.1 q.1.2 q.2.1 q.2.2).length = 2 * n ∧ IsDyck 0 (marked q.1.1 q.1.2 q.2.1 q.2.2)}

/-- The radicand of the generating function. -/
noncomputable def R : PowerSeries ℚ := 1 - 4 * X

/-- The square root of the radicand with constant term 1: (1 + X)^(1/2) evaluated at R - 1. -/
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

/-- The Catalan series C = (1 - S)/(2x): the coefficient of x^n is that of x^(n+1) in (1 - S)/2. -/
noncomputable def Cat : PowerSeries ℚ :=
  PowerSeries.mk fun n => coeff (n + 1) (PowerSeries.C (1 / 2 : ℚ) * (1 - S))

/-- The entry's g.f. x^2 C/((1 - x)^2 sqrt(1 - 4x)). -/
noncomputable def G : PowerSeries ℚ := X ^ 2 * Cat * ((1 - X) ^ 2)⁻¹ * S⁻¹

/-- The g.f. of the entry and Mathar's recurrence, for the count itself. -/
theorem main :
    (∀ n : ℕ, (a n : ℚ) = coeff n G) ∧
    (∀ n : ℕ, 3 ≤ n →
      (-(n : ℚ) + 1) * (a n : ℚ) + (6 * (n : ℚ) - 8) * (a (n - 1) : ℚ)
        + (-9 * (n : ℚ) + 13) * (a (n - 2) : ℚ) + (4 * (n : ℚ) - 6) * (a (n - 3) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a143954_c2
