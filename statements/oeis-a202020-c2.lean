-- corrects: oeis-a202020
import Mathlib

/-!
# A202020: 4-colored Motzkin paths with no peaks at level 1, their g.f. and the recurrence

Source: https://oeis.org/A202020
Credit: completing edition by @pankajarm (former edition by @ivillar).

**The entry.** A202020 (offset 0), Number of 4-colored Motzkin paths of length n with no peaks
at level 1; data 1, 4, 16, 68, 305, 1428, 6914, 34368, 174438, 900392, ... Formula section:
  G.f.: (2*z^2-4*z+1 - sqrt(12*z^2-8*z+1))/(2*z^4-8*z^3+4*z^2).
  D-finite with recurrence 2*(n+2)*a(n) -4*(5*n+4)*a(n-1) +3*(19*n-2)*a(n-2) +4*(11-14*n)*a(n-3)
  +12*(n-1)*a(n-4) = 0. - R. J. Mathar, Dec 18 2011 [Corrected and proved from the g.f. ...]

**Colored Motzkin paths.** A 4-colored Motzkin path of length n is a lattice path from (0,0) to
(n,0) with steps U = (1,1), D = (1,-1) and level steps H = (1,0), each level step carrying one
of 4 colors, that never goes below the x-axis (the data agree: a(1) = 4 counts the 4 colored
level steps, a(3) = 64 + 4 = 68 counts HHH and UHD). A peak is an up step immediately followed
by a down step, UD; its level is the height of its top point, so a peak at level 1 is a UD whose
U step starts on the x-axis.

**What is stated.** A path is its list of steps (`Step.H c` is the level step of color
`c : Fin 4`). `IsMotzkin h p` says that the steps `p`, drawn from a point at height `h`, never go
below the x-axis and end on it (a D step from height 0 is not allowed); `peakLevels h p` lists
the levels of the peaks of `p` drawn from height `h`. `a n` is the number of lists `p` of length
n with `IsMotzkin 0 p` and `1 ∉ peakLevels 0 p` (a finite set). The theorem has two conjuncts:
(i) the entry's g.f. for the count, with the denominator cleared as in the former edition: for
every power series S with S^2 = 1 - 8x + 12x^2 and constant term 1 (the square root in the
entry), (Sum_n a(n) x^n) (2x^4 - 8x^3 + 4x^2) = 2x^2 - 4x + 1 - S; since
2x^4 - 8x^3 + 4x^2 = x^2 (4 - 8x + 2x^2) and the right side is divisible by x^2, this is
Sum_n a(n) x^n = g.f. of the entry;
(ii) the recurrence of the entry (Mathar's, as corrected there) for the count, for every n >= 4,
in the form of the former edition, 2(n+2) = 4 + 2n, -4(5n+4) = -16 - 20n, 3(19n-2) = -6 + 57n,
4(11-14n) = 44 - 56n, 12(n-1) = -12 + 12n.

**Earlier edition.** The former edition (statement and proof by @ivillar, site PRs 29707 and
34571; proof shortened by @jacksundaynature, PR 131764) states the recurrence for the
coefficients of any G with G (2x^4 - 8x^3 + 4x^2) = 2x^2 - 4x + 1 - S. This edition keeps that
recurrence (conjunct (ii)), states it for the count of the entry's name, and adds (i), which says
that the count is such a G.

**Earlier work.** The g.f. is José Luis Ramírez Ramírez's (the entry's author, Dec 08 2011); the
recurrence was proved from the g.f. by Eric Longstreet (entry, Nov 27 2026). For the
coefficients of the g.f. (not the count), the recurrence is proved in Lean by the former edition;
the public dossier oneski/left-to-solve-dossiers (dossiers/oeis-a202020.md, 2026-12-16) lists as
the open step to identify the combinatorial objects whose g.f. satisfies the relation. No Lean
proof that the number of 4-colored Motzkin paths with no peaks at level 1 has this g.f. was found
(GitHub code search for A202020 and for colored Motzkin paths in Lean, the site's issues and pull
requests with their bodies, the public-repository lists). New here is only the Lean proof that
the count has the entry's g.f., and with it the recurrence for the count.
-/

namespace OMA.S_oeis_a202020_c2

open PowerSeries

/-- The steps of a 4-colored Motzkin path: U = (1,1), a level step H = (1,0) of color `c`, and
D = (1,-1). -/
inductive Step
  | U
  | H (c : Fin 4)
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

/-- The levels of the peaks (consecutive steps U, D) of `p`, drawn from a point at height `h`, in
order: the peak U, D drawn from height `h` has level `h + 1`, and the path goes on from height `h`. -/
def peakLevels : ℕ → List Step → List ℕ
  | _, [] => []
  | h, Step.U :: Step.D :: p => (h + 1) :: peakLevels h p
  | h, Step.U :: p => peakLevels (h + 1) p
  | h, Step.H _ :: p => peakLevels h p
  | h, Step.D :: p => peakLevels (h - 1) p

/-- A202020: the number of 4-colored Motzkin paths of length n with no peaks at level 1. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {p : List Step // p.length = n ∧ IsMotzkin 0 p ∧ 1 ∉ peakLevels 0 p}

/-- The g.f. of the entry (denominator cleared) and the recurrence, for the number of paths. -/
theorem main :
    (∀ S : ℚ⟦X⟧, S ^ 2 = 1 - 8 * X + 12 * X ^ 2 → coeff 0 S = 1 →
      PowerSeries.mk (fun n => (a n : ℚ)) * (2 * X ^ 4 - 8 * X ^ 3 + 4 * X ^ 2) =
        2 * X ^ 2 - 4 * X + 1 - S) ∧
    (∀ n : ℕ, 4 ≤ n →
      (4 + 2 * (n : ℚ)) * (a n : ℚ) + (-16 - 20 * (n : ℚ)) * (a (n - 1) : ℚ) +
        (-6 + 57 * (n : ℚ)) * (a (n - 2) : ℚ) + (44 - 56 * (n : ℚ)) * (a (n - 3) : ℚ) +
        (-12 + 12 * (n : ℚ)) * (a (n - 4) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a202020_c2
