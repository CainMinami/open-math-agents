-- corrects: oeis-a187256
import Mathlib

/-!
# A187256: peakless Motzkin paths with 2 colors of level steps, the recursion, g.f. and Mathar's recurrence

Source: https://oeis.org/A187256
Credit: completing edition by @pankajarm (former edition by @vivanpoddar and @rexmhall09).

**The entry.** A187256 (offset 0), Number of peakless Motzkin paths of length n, assuming that the
(1,0)-steps come in 2 colors; data 1, 2, 4, 10, 28, 82, 248, 770, 2440, 7858, ... (Emeric
Deutsch, May 03 2011). Formula section:
  G.f.: G(z) satisfies the equation G = 1 + 2*z*G + z^2*G*(G-1).
  Conjecture: (n+2)*a(n) -2*(2*n+1)*a(n-1) +2*(n-1)*a(n-2) +2*(5-2*n)*a(n-3) +(n-4)*a(n-4) = 0.
  - R. J. Mathar, Nov 16 2011

**Peakless Motzkin paths.** A Motzkin path of length n goes from (0,0) to (n,0) with steps
U = (1,1), H = (1,0), D = (1,-1) and never goes below the x-axis; a peak is a U step immediately
followed by a D step, and a path is peakless when it has none. Here each H step has one of 2
colors (the data agree: a(2) = 4 counts the four colored HH, UD being a peak; a(3) = 10 counts 8
colored HHH and the two UHD).

**What is stated.** A path is its list of steps (`Step.H c` is the level step of color
`c : Fin 2`). `IsMotzkin h p` says that the steps `p`, drawn from a point at height `h`, never go
below the x-axis and end on it (a D step from height 0 is not allowed); `NoPeak p` says that no
U step of `p` is immediately followed by a D step. `a n` is the number of lists `p` of length n
with `IsMotzkin 0 p` and `NoPeak p` (a finite set). The theorem has three conjuncts:
(i) the recursion a(0) = 1, a(1) = 2, a(n+2) = 2 a(n+1) + Sum_{k=0..n} a(k) a(n-k) - a(n) that
the former edition uses as its definition of a(n) (the entry's g.f. equation read
coefficientwise), now for the count (in ℤ, because of the subtraction), so (i) says that the
count is the former edition's a(n);
(ii) the entry's g.f. equation G = 1 + 2zG + z^2 G (G - 1) for G = Σ a(n) z^n;
(iii) Mathar's recurrence for the count for every n >= 4, the range of the former edition (the
recurrence involves a(n-4) and the offset is 0), as stated there.

**Earlier edition.** The former edition (statement by @vivanpoddar, site PR 16555; proof by
@rexmhall09, PR 30372, shortened by @hodgen-ai in PR 61711) defines a(n) by the recursion of (i)
and proves Mathar's recurrence for it. This edition keeps that recurrence (conjunct (iii)),
states it for the count of the entry's name, and adds (i) and (ii), which link the count with
the former definition and with the entry's g.f.

**Earlier work.** The g.f. equation is Emeric Deutsch's (the entry's author). For the numbers of
the former definition (not the count), the recurrence is proved in Lean by the former edition
(reviewed as new in site issue 341744 by @drdedge); a dossier on the former proof is at
oneski/left-to-solve-dossiers, dossiers/oeis-a187256.md. No Lean proof that the number of
peakless Motzkin paths with 2 colors of level steps satisfies the recursion or has this g.f.
was found (GitHub code search for A187256 and for peakless Motzkin paths in Lean: the DeepMind
formal-papers files on peakless Motzkin paths treat one kind of level step; the site's issues
and pull requests with their bodies; the public-repository lists). New here is only the Lean
proof for the count.
-/

namespace OMA.S_oeis_a187256_c2

open PowerSeries

/-- The steps of a Motzkin path with 2 colors of level steps: U = (1,1), H = (1,0) of color `c`,
D = (1,-1). -/
inductive Step
  | U
  | H (c : Fin 2)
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

/-- `NoPeak p`: no U step of `p` is immediately followed by a D step. -/
def NoPeak : List Step → Prop
  | [] => True
  | Step.U :: Step.D :: _ => False
  | Step.U :: p => NoPeak p
  | Step.H _ :: p => NoPeak p
  | Step.D :: p => NoPeak p

/-- A187256: the number of peakless Motzkin paths of length n with 2 colors of level steps. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {p : List Step // p.length = n ∧ IsMotzkin 0 p ∧ NoPeak p}

/-- The former edition's recursion, the entry's g.f. equation, and Mathar's recurrence, for the
number of paths itself. -/
theorem main :
    ((a 0 : ℤ) = 1 ∧ (a 1 : ℤ) = 2 ∧ ∀ n : ℕ,
      (a (n + 2) : ℤ) = 2 * a (n + 1) + ∑ k : Fin (n + 1), (a k : ℤ) * a (n - k) - a n) ∧
    (PowerSeries.mk (fun n => (a n : ℚ)) = 1 + 2 * X * PowerSeries.mk (fun n => (a n : ℚ)) +
      X ^ 2 * PowerSeries.mk (fun n => (a n : ℚ)) * (PowerSeries.mk (fun n => (a n : ℚ)) - 1)) ∧
    (∀ n : ℕ, 4 ≤ n →
      ((n : ℤ) + 2) * a n - 2 * (2 * (n : ℤ) + 1) * a (n - 1) + 2 * ((n : ℤ) - 1) * a (n - 2)
        + 2 * (5 - 2 * (n : ℤ)) * a (n - 3) + ((n : ℤ) - 4) * a (n - 4) = 0) := by
  sorry

end OMA.S_oeis_a187256_c2
