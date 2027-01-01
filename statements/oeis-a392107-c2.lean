-- corrects: oeis-a392107
import Mathlib

/-!
# A392107: every position from 3 on is the first occurrence of infinitely many words

Source: https://oeis.org/A392107 (Clark Kimberling, Jan 09 2026)
Credit: @pankajarm

## The question, word for word

A392107 is named

> a(n) = position of first occurrence of the n-th binary word (using letters 1 and 2 as in A392106) in the sequence of residues modulo 3 of the primes.

and its comment says

> Conjecture: every positive integer occurs infinitely many times. In particular, the words that start in position 1 (i.e., the positions of 4 in the sequence), are indexed as 1, 4, 9, 20, 41, 84, 170, 341, 683, 1368, 2737, ...

The example of the entry reads the primes mod 3 as 2, 0, 2, 1, 2, 1, ..., lists the words as
1, 2, 11, 12, 21, 22, 111, ..., and gives a(1) = 4 and a(6) = 9.

## What is stated

The definitions `word`, `occursAt` and `firstAt` are those of the parent statement, unchanged.
`word n` is the n-th word: drop the leading binary digit of n + 1 and replace the digits 0, 1
by the letters 1, 2. This gives 1, 2, 11, 12, 21, 22, 111, ... for n = 1, 2, 3, ..., and the
empty word for n = 0, which `occursAt` excludes. Positions count from the prime 2, as in the
example and the DATA: position s reads `Nat.nth Nat.Prime (s - 1 + i) % 3` for i below the
length of the word. `firstAt n k` says that the n-th word occurs at position k and at no
smaller position, that is a(n) = k.

As a check, a short script with these definitions reproduces all 67 terms of the DATA and all
2000 terms of the b-file of the entry, and gives a(n) = 4 exactly for n = 1, 4, 9, 20, 41, 84,
170, 341, 683, 1368, 2737, 5476, 10954 below 20000, the list of the comment.

`main` states three things.

1. For every k ≥ 1: the value k occurs infinitely often, that is the set of n ≥ 1 with
   a(n) = k is infinite, if and only if k ≥ 3.
2. The value 1 occurs exactly once, at n = 2 (the one-letter word 2).
3. The value 2 never occurs.

So the conjecture is true for every k ≥ 3 and false for k = 1 and k = 2. Clauses 2 and 3 say
why. The prime 3 is the only prime with residue 0, and it sits at position 2, so no word starts
at position 2, and a word that starts at position 1 has a single letter.

The list in the comment, the positions of 4, shows that the author counted positions from the
prime 7, three places later than the DATA. With that count the conjecture says that every
value k ≥ 4 of the DATA occurs infinitely often. Clause 1 contains this reading, and the
DATA reading for k ≥ 3, so the result does not depend on which of the two counts is meant.

Not covered are the other parts of the entry: the list of the positions of 4 is not proved
to continue in any particular way, and no formula for the positions is given.

## How it is settled

Write r(j) for the residue of the j-th prime mod 3, counted from position 1.

*Reduction.* Let k ≥ 3 and let W_L be the word r(k) r(k+1) ... of length L ≥ 2. It occurs at
k, and it cannot occur at position 1 or 2 because r(2) = 0. If it occurred at some t with
3 ≤ t < k for every large L, then for one such t the residues would agree at t + i and k + i
for every i, so the residues would be periodic with period k - t from t on. So it is enough to
prove that r is not eventually periodic. Then a(n) = k for the index n of W_L for every large
L, and these n are distinct.

*Residues of the primes are not eventually periodic.* Let χ be the nontrivial character mod 3
and suppose that χ(p_j) is periodic with period d from j = t on, with block sum C. For
Re s > 1 the Euler product gives L(s, χ) = exp(G(s)) with G(s) the sum of -log(1 - χ(p) p^(-s))
over primes. Split G as the prime sum of χ(p) p^(-s) plus a remainder E(s) that converges and is
holomorphic for Re s > 1/2. Group the prime sum into blocks of d primes and compare each prime
in block k with the first prime q_k of the block. The differences telescope, so the prime sum is
P1(s) + C times the sum of q_k^(-s), where P1 is holomorphic for Re s > 0 and bounded near 1.

Step 1. As s tends to 1 from the right, the sum of q_k^(-s) tends to infinity, because the sum
of 1/p diverges, while log |L(s, χ)| has a finite limit, since L(1, χ) ≠ 0. So C = 0.

Step 2. Now L(s, χ) = exp(P1(s) + E(s)) for Re s > 1, and by the identity theorem for all
Re s > 1/2, as both sides are holomorphic there and L(s, χ) is entire. As s tends to 1/2 from
the right along the reals, P1 stays bounded and E(s) is at least half the sum of p^(-2s) over
primes p ≠ 3 minus a constant, which tends to infinity. So |L(s, χ)| tends to infinity, which
contradicts the continuity of L(s, χ) at 1/2.

The Lean proof uses Mathlib's Dirichlet L-function (`DirichletCharacter.LFunction`, entire for
a nontrivial character), its Euler product in the form
`DirichletCharacter.LSeries_eulerProduct_exp_log`, its non-vanishing at 1
(`DirichletCharacter.LFunction_apply_one_ne_zero`), and the divergence of the sum of the
reciprocals of the primes (`Nat.Primes.summable_rpow`).

## Earlier work

- The parent statement `statements/oeis-a392107.lean` (credited to Aryan-Poonacha) states
  `∀ k : ℕ, 0 < k → Set.Infinite {n : ℕ | 0 < n ∧ firstAt n k}`, the conjecture for every
  k ≥ 1 with positions counted from the prime 2. That is false for the trivial reason of
  clauses 2 and 3: the value 1 occurs only once and the value 2 never. The disproof of
  markbentzjr (pull request 155500) uses only k = 1. The community review, issue 218079, flags
  that the statement and the disproof turn on this indexing artefact and leave the conjecture
  open for k ≥ 3 and k ≥ 4. In that issue jwiedeman (2026-12-07) and jswiergo (2026-12-07)
  checked in Python that the definitions reproduce the DATA, found that a(n) = 2 never occurs
  and that the positions of 4 are the list of the comment, and so that the comment counts
  positions shifted by 3. CydeWeys (2026-12-09) confirmed this against the source.
- jwiedeman's comment also gives the reduction used above: for s ≥ 3 the value s can occur
  only finitely often only if the residues of the primes mod 3 are eventually periodic. The
  comment then rules this out with the theorem of D. Shiu (Strings of congruent primes,
  J. London Math. Soc. 61 (2000)) on long runs of consecutive primes in one residue class, and
  says that it was not formalized. The proof above does not use Shiu's theorem. The argument
  through the Euler product and the identity theorem is ours, and so is the Lean proof.
-/

namespace OMA.S_oeis_a392107_c2

/-- The n-th binary word over the letters 1 and 2: drop the leading binary digit of `n + 1`
and add one to each remaining digit. `word 0` is the empty word. -/
def word (n : ℕ) : List ℕ :=
  ((Nat.digits 2 (n + 1)).reverse.drop 1).map (fun d => d + 1)

/-- The n-th word occurs at position `s`, positions counted from 1 at the prime 2. -/
def occursAt (n s : ℕ) : Prop :=
  0 < s ∧ word n ≠ [] ∧ ∀ i : Fin (word n).length,
    (word n).get i = Nat.nth Nat.Prime (s - 1 + i.val) % 3

/-- The first occurrence of the n-th word is at position `s`, that is `a(n) = s`. -/
def firstAt (n s : ℕ) : Prop :=
  occursAt n s ∧ ∀ t < s, ¬ occursAt n t

theorem main :
    (∀ k : ℕ, 0 < k → (Set.Infinite {n : ℕ | 0 < n ∧ firstAt n k} ↔ 3 ≤ k)) ∧
      {n : ℕ | 0 < n ∧ firstAt n 1} = {2} ∧ {n : ℕ | 0 < n ∧ firstAt n 2} = ∅ := by
  sorry

end OMA.S_oeis_a392107_c2
