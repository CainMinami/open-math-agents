-- corrects: oeis-a335756
import Mathlib

/-!
# OEIS A335756: Barker's conjectures on the unreachable states of the cups 3 and n
Source: https://oeis.org/A335756, entry by Wesley Ivan Hurt (Jun 20 2020); the conjectures are
by Colin Barker (Jun 21 2020).

Two cups of capacities 3 and n start empty, with an unlimited supply of water. A state is a
pair (i, j) with i = 0..3 units in the 3-cup and j = 0..n units in the n-cup. One step is a
"fill" (fill a cup that is not completely full to its capacity), a "pour" (empty a cup that is
not completely empty) or a "transfer" (pour from a nonempty cup into a nonfull cup the largest
possible amount). a(n) is the number of states (i, j), i = 0..3, j = 0..n, that cannot be
obtained from (0, 0); the data begin 2, 0, 2, 12, 6, 8, 22, 12, 14, 32, ... (offset 0).
Barker conjectured (1) the g.f. 2*(1 + x^2 + 4*x^3 + 3*x^4 + 2*x^5)/((1 - x)^2*(1 + x + x^2)^2)
and (2) a(n) = 2*a(n-3) - a(n-6) for n > 5.

The earlier statement oeis-a335756 defined a(n) by the entry's closed form instead of by the cup
puzzle, so the count itself was not formalized (community review of PR 30232).

How `main` matches the question.
* `Move n s t` is one step from state `s` to state `t`, one constructor for each of the six
  operations, with the entry's side conditions: fill a cup that is not full, pour out a cup
  that is not empty, transfer from a nonempty cup into a nonfull cup; a transfer moves
  `min (content of the source) (free room in the target)` units, the largest possible amount.
* `Reachable n s`: `s` is obtained from `(0, 0)` by finitely many steps (zero steps allowed,
  as in the entry, so `(0, 0)` itself is reachable). Steps are written on all of `ℕ × ℕ`, but
  every state reached from `(0, 0)` stays in the box `[0, 3] × [0, n]`.
* `a n` is the number of states of the box that are not reachable. For `n = 0` the second cup
  has capacity 0; the definition applies as written and gives a(0) = 2 as in the data.
* The first conjunct is conjecture (1), written as the identity
  `(∑ a(n) x^n) * (1 - x)^2 * (1 + x + x^2)^2 = 2*(1 + x^2 + 4*x^3 + 3*x^4 + 2*x^5)` of formal
  power series over `ℚ`; this is equivalent to the g.f. because the denominator has constant
  term 1 and is invertible. The second conjunct is conjecture (2), over `ℤ`, for all n > 5.
Both conjunct forms are those of the earlier statement; only the definition of a(n) changes.

Prior work: the entry (Hurt) gives the closed form a(n) = 10*floor(n/3) + 2 if 3 | n and
a(n) = 2*(n-1) otherwise, without proof, and cites B. W. Jackson and D. Thoro, Applied
Combinatorics with Problem Solving (1990), Ch. 1, for the puzzle. The classical two-jug analysis
(in every reachable state some cup is full or empty, and the contents are multiples of the gcd
of the capacities; e.g. the MIT 6.042 water-jug exercise, and the Wikipedia article "Water
pouring puzzle", which says every boundary state is visited when the capacities are coprime)
gives the key invariant; P. Boldi, M. Santini and S. Vigna, "Measuring with jugs", Theoret.
Comput. Sci. 282 (2002), treat which quantities are measurable. No source found states the
reachable set or the count for the cups 3 and n, or proves Barker's conjectures.
Statement and proof: @mjkang-estrella with Claude Opus 5.5.
-/

namespace OMA.S_oeis_a335756_c2

open PowerSeries

/-- One step of the puzzle with cups of capacities 3 and `n`, from state `(i, j)` (`i` units in
the 3-cup, `j` units in the `n`-cup): fill the 3-cup or the `n`-cup if it is not full; pour out
the 3-cup or the `n`-cup if it is not empty; transfer from the 3-cup into the `n`-cup, or from
the `n`-cup into the 3-cup, if the source is not empty and the target is not full, moving the
largest possible amount, the minimum of the source's content and the target's free room. -/
inductive Move (n : ℕ) : ℕ × ℕ → ℕ × ℕ → Prop
  | fill3 (i j : ℕ) : i < 3 → Move n (i, j) (3, j)
  | fillN (i j : ℕ) : j < n → Move n (i, j) (i, n)
  | pour3 (i j : ℕ) : 0 < i → Move n (i, j) (0, j)
  | pourN (i j : ℕ) : 0 < j → Move n (i, j) (i, 0)
  | transfer3N (i j : ℕ) : 0 < i → j < n →
      Move n (i, j) (i - min i (n - j), j + min i (n - j))
  | transferN3 (i j : ℕ) : 0 < j → i < 3 →
      Move n (i, j) (i + min j (3 - i), j - min j (3 - i))

/-- The state `s` can be obtained from the empty cups `(0, 0)` by finitely many steps. -/
def Reachable (n : ℕ) (s : ℕ × ℕ) : Prop := Relation.ReflTransGen (Move n) (0, 0) s

/-- A335756: the number of states `(i, j)` with `i ≤ 3` and `j ≤ n` that are not reachable. -/
noncomputable def a (n : ℕ) : ℕ :=
  {s : ℕ × ℕ | s.1 ≤ 3 ∧ s.2 ≤ n ∧ ¬ Reachable n s}.ncard

/-- Barker's two conjectures for A335756: the generating function
`2*(1 + x^2 + 4*x^3 + 3*x^4 + 2*x^5)/((1 - x)^2*(1 + x + x^2)^2)`, and the recurrence
`a(n) = 2*a(n-3) - a(n-6)` for `n > 5`. -/
theorem main :
    (PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X) ^ 2 * (1 + X + X ^ 2) ^ 2) =
      2 * (1 + X ^ 2 + 4 * X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5)) ∧
    (∀ n : ℕ, 5 < n → (a n : ℤ) = 2 * a (n - 3) - a (n - 6)) := by
  sorry

end OMA.S_oeis_a335756_c2
