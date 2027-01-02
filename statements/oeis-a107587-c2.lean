-- corrects: oeis-a107587
import Mathlib

/-!
# A107587: Motzkin paths with an even number of up steps, the binomial-Catalan sum and Mathar's recurrences

Source: https://oeis.org/A107587
Credit: completing edition by @pankajarm (former edition by @sntntHb).

**The entry.** A107587 (offset 0), Number of Motzkin n-paths with an even number of up steps;
data 1, 1, 1, 1, 3, 11, 31, 71, 155, 379, 1051, 2971, 8053, ... (Paul Barry). Comment: Number of
Motzkin n-paths with only steps F=(1,0) or with an even number of steps U=(1,1) and, accordingly,
D=(1,-1). Formula section:
  a(n) = Sum_{k=0..floor(n/2)} binomial(n, 2*k) * A000108(k) * ((k+1) mod 2).
  Conjecture: n*(n+2)*a(n) + (-5*n^2-n+3)*a(n-1) + (10*n^2-16*n+3)*a(n-2)
  + (-10*n^2+34*n-27)*a(n-3) - (11*n-5)*(n-3)*a(n-4) + 15*(n-3)*(n-4)*a(n-5) = 0.
  Conjecture: n*(n-2)*(n+2)*a(n) - (2*n-1)*(2*n^2-2*n-3)*a(n-1) + 3*(n-1)*(2*n^2-4*n+1)*a(n-2)
  - 2*(n-1)*(n-2)*(2*n-3)*a(n-3) - 15*(n-1)*(n-2)*(n-3)*a(n-4) = 0. - R. J. Mathar, Feb 20 2015
  [both checked for n = 0..800 by Gennady Eremin, Jan 25 2021]

**The paths.** A Motzkin path of length n has steps U = (1,1), H = (1,0) (the entry's F),
D = (1,-1), goes from (0,0) to (n,0) and never goes below the x-axis.

**What is stated.** A path is its list of steps. `IsMotzkin h p` says that the steps `p`, drawn
from a point at height `h`, never go below the x-axis and end on it. `a n` is the number of lists
`p` of length n with `IsMotzkin 0 p` whose number of U steps is even (a finite set; a Python
enumeration of these definitions gives the data above up to n = 12). Mathlib's `catalan` is
A000108. The theorem has three conjuncts:
(i) for every n, a(n) is the entry's sum Sum_{k=0..floor(n/2)} binomial(n, 2k) catalan(k)
((k+1) mod 2), the former edition's definition of a(n);
(ii), (iii) Mathar's two recurrences for the count, stated over the integers where all their
terms are defined (n >= 5 and n >= 4), as in the former edition.

**Earlier edition.** The former edition (statement by @sntntHb; proof by @CubeJerry on main, see
the record of this pair) takes the entry's sum as the definition of a(n) and proves the two
recurrences for it. This edition keeps those recurrences (conjuncts (ii), (iii)), states them for
the count of the entry's name, and adds (i), which links the count with the sum.

**Earlier work.** The sum is in the entry (it counts the paths by their number k of U steps:
choose the 2k positions of the U and D steps and a Dyck word on them); the recurrences are proved
in Lean for the sum by the former edition. No Lean proof that the Motzkin paths with an even
number of up steps are counted by this sum was found (the entry's links, the site's review files,
the public Lean libraries we check, the lists of other pairs). New here is only the Lean proof
that the count equals the sum, and with it the recurrences for the count.
-/

namespace OMA.S_oeis_a107587_c2

/-- The steps of a Motzkin path: U = (1,1), H = (1,0), D = (1,-1). -/
inductive Step
  | U
  | H
  | D
  deriving DecidableEq

/-- `IsMotzkin h p`: the steps `p`, drawn from a point at height `h`, never go below the x-axis
and end on it. A D step from height 0 would go below the axis. -/
def IsMotzkin : ℕ → List Step → Prop
  | h, [] => h = 0
  | h, Step.U :: p => IsMotzkin (h + 1) p
  | h, Step.H :: p => IsMotzkin h p
  | 0, Step.D :: _ => False
  | h + 1, Step.D :: p => IsMotzkin h p

/-- A107587: the number of Motzkin paths of length n with an even number of up steps. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {p : List Step // p.length = n ∧ IsMotzkin 0 p ∧ Even (p.count Step.U)}

/-- The entry's sum, Mathar's two recurrences, for the count itself. -/
theorem main :
    (∀ n : ℕ, a n =
      ∑ k ∈ Finset.range (n / 2 + 1), Nat.choose n (2 * k) * catalan k * ((k + 1) % 2)) ∧
    (∀ n : ℕ, 5 ≤ n →
      (n : ℤ) * ((n : ℤ) + 2) * (a n : ℤ) + (-5 * (n : ℤ) ^ 2 - n + 3) * (a (n - 1) : ℤ) +
        (10 * (n : ℤ) ^ 2 - 16 * n + 3) * (a (n - 2) : ℤ) +
        (-10 * (n : ℤ) ^ 2 + 34 * n - 27) * (a (n - 3) : ℤ) -
        (11 * (n : ℤ) - 5) * ((n : ℤ) - 3) * (a (n - 4) : ℤ) +
        15 * ((n : ℤ) - 3) * ((n : ℤ) - 4) * (a (n - 5) : ℤ) = 0) ∧
    (∀ n : ℕ, 4 ≤ n →
      (n : ℤ) * ((n : ℤ) - 2) * ((n : ℤ) + 2) * (a n : ℤ) -
        (2 * (n : ℤ) - 1) * (2 * (n : ℤ) ^ 2 - 2 * n - 3) * (a (n - 1) : ℤ) +
        3 * ((n : ℤ) - 1) * (2 * (n : ℤ) ^ 2 - 4 * n + 1) * (a (n - 2) : ℤ) -
        2 * ((n : ℤ) - 1) * ((n : ℤ) - 2) * (2 * (n : ℤ) - 3) * (a (n - 3) : ℤ) -
        15 * ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((n : ℤ) - 3) * (a (n - 4) : ℤ) = 0) := by
  sorry

end OMA.S_oeis_a107587_c2
