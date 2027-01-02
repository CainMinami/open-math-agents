-- corrects: oeis-a191790-c2
import Mathlib

/-!
# A191790: both recurrences for base pyramids in Dyck prefixes

Source: https://oeis.org/A191790

This adds the second recurrence for the number of base pyramids in all length-`n`
prefixes of Dyck paths. The first recurrence starts at `n = 5`, and the second starts
at `n = 4`, so all lagged indices are nonnegative. The path count and its
generating-function identity come from `oeis-a191790-c2`. The series `G` is
the entry's ordinary generating function multiplied by `X`.
-/

namespace OMA.S_oeis_a191790_c3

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

/-- `IsPyr p`: the steps `p` begin with a pyramid U^j D^j, j >= 1. -/
def IsPyr (p : List Step) : Prop :=
  ∃ j : ℕ, 1 ≤ j ∧ p.take (2 * j) = List.replicate j Step.U ++ List.replicate j Step.D

open Classical in
/-- `basePyramids h p`: drawn from height `h`, the number of points of `p` on the x-axis where a
pyramid U^j D^j (j >= 1) begins. -/
noncomputable def basePyramids : ℕ → List Step → ℕ
  | _, [] => 0
  | h, Step.U :: p =>
    (if h = 0 ∧ IsPyr (Step.U :: p) then 1 else 0) + basePyramids (h + 1) p
  | h, Step.D :: p => basePyramids (h - 1) p

/-- A191790: the number of base pyramids in all left factors of Dyck paths of length n, that is,
the number of pairs of such a left factor p and a number i < basePyramids 0 p. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {q : List Step × ℕ // q.1.length = n ∧ IsLeftFactor 0 q.1 ∧ q.2 < basePyramids 0 q.1}

/-- The radicand of the generating function. -/
noncomputable def R : PowerSeries ℚ := 1 - 4 * X ^ 2

/-- The square root of the radicand with constant term 1: (1 + X)^(1/2) evaluated at R - 1. -/
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

/-- x times the entry's g.f., in the normal form of the former edition. -/
noncomputable def G : PowerSeries ℚ :=
  (-1 + X + 2 * X ^ 2 + (1 - X) * S) * (2 - 4 * X - 2 * X ^ 2 + 4 * X ^ 3 : PowerSeries ℚ)⁻¹

theorem main :
    (∀ n : ℕ, (a n : ℚ) = coeff (n + 1) G) ∧
    (∀ n : ℕ, 5 ≤ n →
      ((n : ℚ) + 1) * (a n : ℚ) + (-(n : ℚ) - 1) * (a (n - 1) : ℚ)
        + (-5 * (n : ℚ) + 5) * (a (n - 2) : ℚ) + (5 * (n : ℚ) - 11) * (a (n - 3) : ℚ)
        + (4 * (n : ℚ) - 6) * (a (n - 4) : ℚ) + (-4 * (n : ℚ) + 12) * (a (n - 5) : ℚ) = 0) ∧
    (∀ n : ℕ, 4 ≤ n →
      (-((n : ℚ) + 1) * ((n : ℚ) - 2)) * (a n : ℚ)
        + 2 * ((n : ℚ) - 1) * (a (n - 1) : ℚ)
        + (5 * (n : ℚ) - 3) * ((n : ℚ) - 2) * (a (n - 2) : ℚ)
        + 2 * (-(n : ℚ) + 1) * (a (n - 3) : ℚ)
        - 4 * ((n : ℚ) - 1) * ((n : ℚ) - 2) * (a (n - 4) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a191790_c3
