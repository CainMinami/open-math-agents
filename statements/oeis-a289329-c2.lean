-- corrects: oeis-a289329
import Mathlib

/-!
# A289329: the Nim counting polynomials, with the plays of Nim counted as move sequences

Source: https://oeis.org/A289329
Credit: completing edition by @pankajarm (former edition: oeis-a289329 on upstream main, whose
statement and proof files name no GitHub author).

**The entry.** A289329 (offset 0, by Jane Wang, Jul 02 2017): Triangle of coefficients of
polynomials p_n(x) (exponents in increasing order) where 2^(x-n-1)p_n(x)/n! counts the ways a
game of Nim with two piles of sizes x and n can be played out (x > 0, n >= 0). Comments: The
polynomials p_n(x) are monic. The coefficients are conjectured to be positive integers. Data
1, 3, 1, 26, 13, 1, 330, 215, 30, 1, ...

**What is stated.** A position is the pair of pile sizes, the piles being distinguishable. A move
is a pair `(b, k)`: it removes `k` objects, `1 ≤ k`, from the first pile (`b = false`) or the
second pile (`b = true`), and `k` is at most the size of that pile. A way of playing out the game
from a position is the whole sequence of moves, each a move at the position it is made in, after
which both piles are empty; `nim x n` is the number of such sequences from the piles `x` and `n`.
Empty case: from the piles `0` and `0` the only way is the empty sequence of moves, so
`nim 0 0 = 1`; the theorem only uses `x > 0`. The theorem is the former edition's main, word for
word, for this count: for every `n` there is an integer polynomial `p` of degree `n` whose
coefficients of `x^0, ..., x^n` are positive and which satisfies the entry's defining relation
`2^x p(x) = 2^(n+1) n! nim x n` (the relation of the name with the power of 2 multiplied out) for
every integer `x > 0`. Such a `p` is the entry's `p_n`, since a polynomial is determined by its
values at infinitely many points.

**Earlier edition.** The former edition on upstream main (oeis-a289329; its statement names the
entry's author, Jane Wang, and neither its statement nor its merged proof names a GitHub
author) defines `nim x n` by the first-move recursion (1 at `(0, 0)`, otherwise the sum of
`nim i n` over `i < x` and of `nim x j` over `j < n`) and proves the positivity conjecture for
that recursion. This edition
keeps that conjunct word for word and states it for the number of move sequences itself.

**Earlier work.** The recursion and the counts are in M. Harned and M. Rittenberg, NIM Counting,
Part 2, Girls' Angle Bulletin 10 (5) (2017), 6-10 (cited by the entry). The Lean proof of the
positivity is the former edition's, reused with credit. No Lean proof that the move sequences
are counted by the recursion was found (upstream main, the taken list, chalu72's branch list and
our lane branches); none found otherwise. New here is only the Lean proof for the move sequences.
-/

namespace OMA.S_oeis_a289329_c2

/-- The piles after the move `m` from the piles `p`: `m.2` objects are taken from the first pile
when `m.1 = false`, from the second pile when `m.1 = true`. -/
def afterMove (p : ℕ × ℕ) (m : Bool × ℕ) : ℕ × ℕ :=
  if m.1 then (p.1, p.2 - m.2) else (p.1 - m.2, p.2)

/-- `m` is a move at the piles `p`: it removes one or more objects, and at most all of them, from
its pile. -/
def IsMove (p : ℕ × ℕ) (m : Bool × ℕ) : Prop :=
  1 ≤ m.2 ∧ m.2 ≤ (if m.1 then p.2 else p.1)

/-- The sequence of moves `ms` plays out the game from the piles `p`: each move is a move at the
position where it is made, and after the last move both piles are empty. -/
def PlaysOut : ℕ × ℕ → List (Bool × ℕ) → Prop
  | p, [] => p = (0, 0)
  | p, m :: ms => IsMove p m ∧ PlaysOut (afterMove p m) ms

/-- The number of ways a game of Nim with two piles of sizes `x` and `n` can be played out: the
number of sequences of moves that play it out. -/
noncomputable def nim (x n : ℕ) : ℕ :=
  Set.ncard {ms : List (Bool × ℕ) | PlaysOut (x, n) ms}

/-- The positivity conjecture of A289329 (the former edition's main, word for word), for the
number of plays of Nim. -/
theorem main : ∀ n : ℕ, ∃ p : Polynomial ℤ, p.natDegree = n ∧ (∀ k ≤ n, 0 < p.coeff k) ∧
    ∀ x : ℕ, 0 < x →
      (2 : ℚ) ^ x * ((p.eval (x : ℤ) : ℤ) : ℚ) = 2 ^ (n + 1) * (n.factorial : ℚ) * (nim x n : ℚ) := by
  sorry

end OMA.S_oeis_a289329_c2
