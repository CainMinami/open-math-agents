-- corrects: oeis-a143013
import Mathlib

/-!
# A143013: Motzkin paths with a final kind of level step, the recursion, g.f. and Mathar's recurrence

Source: https://oeis.org/A143013
Credit: completing edition by @pankajarm (former edition by @vivanpoddar).

**The entry.** A143013 (offset 0), Number of Motzkin n-paths with two kinds of level steps one of
which is a final step; data 1, 2, 3, 7, 17, 43, 114, 310, 861, 2433, ... (Michael Somos, Jul 15
2008). Formula section:
  Words on alphabet {U,D,L,F} of length n where U is upstep, D is downstep, L and F are level
  steps and F can only be immediately followed by D or end of word with defining equation
  A = 1 + F + LA + UADA.
  G.f. A(x) satisfies: A(x) = 1 + x + A(x)*x + (A(x)*x)^2.
  Conjecture: (n+2)*a(n) -(2*n+1)*a(n-1) +3*(1-n)*a(n-2) +2*(5-2*n)*a(n-3)=0. - R. J. Mathar,
  Oct 25 2012

**The paths.** As the entry says, a path of length n is a word of n letters U = (1,1),
D = (1,-1), L = (1,0), F = (1,0) that goes from (0,0) to (n,0) and never below the x-axis, in
which every F is immediately followed by D or is the last letter (the data agree: a(1) = 2
counts L and F; a(2) = 3 counts LL, LF and UD).

**What is stated.** A path is its list of steps. `IsMotzkin h p` says that the steps `p`, drawn
from a point at height `h`, never go below the x-axis and end on it (a D step from height 0 is
not allowed); `FinalOK p` says that every F of `p` is immediately followed by D or is the last
step. `a n` is the number of lists `p` of length n with `IsMotzkin 0 p` and `FinalOK p` (a
finite set). The theorem has three conjuncts:
(i) the recursion a(0) = 1, a(1) = 2, a(n+2) = a(n+1) + Sum_{k=0..n} a(k) a(n-k) that the former
edition uses as its definition of a(n) (the entry's g.f. equation read coefficientwise), now for
the count, so (i) says that the count is the former edition's a(n);
(ii) the entry's g.f. equation A(x) = 1 + x + A(x) x + (A(x) x)^2 for A = Σ a(n) x^n;
(iii) Mathar's recurrence for the count for every n >= 3, the range of the former edition (the
recurrence involves a(n-3) and the offset is 0), as stated there.

**Earlier edition.** The former edition (statement by @vivanpoddar, site PR 16559; the proof on
main, shortened by @hodgen-ai in PR 61064 and in @Ixionnyu's batch PR 402819) defines a(n) by the
recursion of (i) and proves Mathar's recurrence for it. This edition keeps that recurrence
(conjunct (iii)), states it for the count of the entry's name, and adds (i) and (ii), which link
the count with the former definition and with the entry's g.f.

**Earlier work.** The defining equation is Michael Somos's (the entry's author). For the numbers
of the former definition (not the count), the recurrence is proved in Lean by the former
edition; a dossier on the former proof is at oneski/left-to-solve-dossiers,
dossiers/oeis-a143013.md. No Lean proof that the number of these paths satisfies the recursion
or has this g.f. was found (GitHub code search for A143013 and for the paths in Lean, the
site's issues and pull requests with their bodies, the public-repository lists). New here is
only the Lean proof for the count.
-/

namespace OMA.S_oeis_a143013_c2

open PowerSeries

/-- The steps: U = (1,1), D = (1,-1), and the two level steps L and F (both (1,0)). -/
inductive Step
  | U
  | D
  | L
  | F
  deriving DecidableEq

/-- `IsMotzkin h p`: the steps `p`, drawn from a point at height `h`, never go below the x-axis
and end on it. A D step from height 0 would go below the axis. -/
def IsMotzkin : ℕ → List Step → Prop
  | h, [] => h = 0
  | h, Step.U :: p => IsMotzkin (h + 1) p
  | 0, Step.D :: _ => False
  | h + 1, Step.D :: p => IsMotzkin h p
  | h, Step.L :: p => IsMotzkin h p
  | h, Step.F :: p => IsMotzkin h p

/-- `FinalOK p`: every F of `p` is immediately followed by D or is the last step. -/
def FinalOK : List Step → Prop
  | [] => True
  | Step.U :: p => FinalOK p
  | Step.D :: p => FinalOK p
  | Step.L :: p => FinalOK p
  | [Step.F] => True
  | Step.F :: Step.D :: p => FinalOK (Step.D :: p)
  | Step.F :: Step.U :: _ => False
  | Step.F :: Step.L :: _ => False
  | Step.F :: Step.F :: _ => False

/-- A143013: the number of Motzkin n-paths with two kinds of level steps one of which is a final
step. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {p : List Step // p.length = n ∧ IsMotzkin 0 p ∧ FinalOK p}

/-- The former edition's recursion, the entry's g.f. equation, and Mathar's recurrence, for the
number of paths itself. -/
theorem main :
    (a 0 = 1 ∧ a 1 = 2 ∧ ∀ n : ℕ, a (n + 2) = a (n + 1) + ∑ k : Fin (n + 1), a k * a (n - k)) ∧
    (PowerSeries.mk (fun n => (a n : ℚ)) = 1 + X + PowerSeries.mk (fun n => (a n : ℚ)) * X +
      (PowerSeries.mk (fun n => (a n : ℚ)) * X) ^ 2) ∧
    (∀ n : ℕ, 3 ≤ n →
      ((n : ℤ) + 2) * a n - (2 * (n : ℤ) + 1) * a (n - 1) + 3 * (1 - (n : ℤ)) * a (n - 2)
        + 2 * (5 - 2 * (n : ℤ)) * a (n - 3) = 0) := by
  sorry

end OMA.S_oeis_a143013_c2
