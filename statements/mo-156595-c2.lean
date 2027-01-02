-- corrects: mo-156595
import Mathlib

/-!
# A closed formula for the triangular-row function of mo-156595 (corrected edition)

Source: https://mathoverflow.net/questions/156595 (Arturo Magidin, 2014-02-03, 0 answers).
Sequence: https://oeis.org/A111138

Credit: @pankajarm

## What the question asks

There is no content/rewrites entry for this id in the shard that covers the range mo-155430 to
mo-156686, so the MathOverflow text is the question. The post defines, for a nonnegative integer
`m`, the decomposition `m = (T choose 2) + s` with `0 <= s < T`, sets
`f m = (T choose 3) + (s choose 2)` (sequence A111138), and asks: I would like a formula for `f`
in terms of `m`. The best I can do right now is to find the value of `T`, which if I am not
mistaken is given by `T = floor ((1 + sqrt (1 + 8 m)) / 2)`, and then replace `s` with `m - T` and
just expand the binomial coefficients. Is there a simpler expression for `f`? Also, am I correct
that the function grows as `(8 m) ^ (3/2)`?

## What the parent statement got wrong

`statements/mo-156595.lean` answers only the growth question: it proves that `TriCount t s` is
within `12 m` of `(sqrt (2 m)) ^ 3 / 6` and that the ratio tends to `1 / 6`. That growth was
already settled in the 2014 comments on the question (Gerhard Paseman, Lucia and Henry). The
upstream review issue 163751 states the gap as: no closed formula is stated; only the asymptotic
part. The parent is proved on upstream main, so nothing about the growth is part of `main` here.

## What `main` states

1. For every `m` the decomposition is unique: there is exactly one pair `(t, s)` with `s < t` and
   `m = (t choose 2) + s`, so `f` is well defined by the recipe in the post.
2. The asker's own guess for `T` is correct: if `m = (t choose 2) + s` with `s < t`, then
   `t = (Nat.sqrt (8 * m + 1) + 1) / 2`, which is the integer `floor ((1 + sqrt (1 + 8 m)) / 2)`.
3. A closed formula with one integer square root and no case distinction, Gerald Hillier's formula
   for A111138: with `R m = (Nat.sqrt (8 * m) + 1) / 2`, the integer nearest to `sqrt (2 m)`, every
   positive `m` satisfies
   `f m = (R m choose 3) + ((m - (R m choose 2)) choose 2)`,
   where `f m` is the value `(t choose 3) + (s choose 2)` of the post's own decomposition. The
   point is that the single expression on the right is correct for every positive `m`, including
   the triangular ones where the nearest integer to `sqrt (2 m)` is one less than the post's `T`.

Scope: `main` answers the first question of the post, the one the parent leaves open, by proving
the asker's formula for `T` correct and by proving a closed formula for `f m` that needs one
integer square root and no case split, namely the formula Gerald Hillier added to OEIS A111138 in
2017. It does NOT claim that no shorter expression exists, it does not give a formula free of
square roots or floors (none is known to this author and OEIS A111138 lists none), and it says
nothing about the growth question of the post, which the parent statement already settles on main.

## Earlier work

- Arturo Magidin is the asker and the author of OEIS A111138 (2005-10-17, definition corrected
  2006-02-01). The decomposition and the value `(T choose 3) + (s choose 2)` are his, and the
  sequence arises in his work on capable groups of prime exponent and class two
  (arXiv:math/0506578).
- Gerald Hillier, formula line of OEIS A111138, dated 2017-11-18: `a(N) = Comb(T,2) + Comb(R,3)`
  where `R = Round (Sqrt (2 N))` and `T = N - Comb(R,2)`. Part 3 is exactly this formula; only the
  Lean formalization and the nearest-integer form `(Nat.sqrt (8 N) + 1) / 2` are added here, and
  no novelty is claimed for the mathematics.
- Robert G. Wilson v, Mathematica program in OEIS A111138, 2006-02-01, uses
  `b n = n - Floor [(Sqrt [8 n + 1] - 1) / 2]`, the same integer square root as part 2. Kevin Ryde,
  PARI program in OEIS A111138, 2024-10-26, computes the value with `sqrtint`. Gionata Neri,
  comment in OEIS A111138, 2015-09-04: the sequence is the partial sums of A002262; that
  description is not used here.
- The MathOverflow question has no answers. Its comments (2014-02-03 and 2014-02-07) are by
  Gerhard Paseman, Lucia and Henry and concern only the growth; Henry gives
  `f m <= (m / 6) * (sqrt (8 m + 1) - 3)`. None of them gives a closed formula.
- Upstream: no issue or pull request mentions mo-156595-c2. Issue 163751 is the open review of the
  parent. The pull requests on the parent id (38344, 42320, 103159, 182792, 200438, 287951, 299787,
  299788, 302877, 304577, 304579, 312001) are proofs of the parent statement and conjunction-split
  reductions of it; reductions/mo-156595.R1.lean was read and only splits `main` into its two
  asymptotic conjuncts.
- Public Lean searched 2027-01-01 with `gh api search/code`: A111138 (0 hits), TriRep TriCount
  (0 hits), choose 3 choose 2 triangular decomposition sqrt (131 generic hits, none about this
  sequence), and a repository-scoped search over google-deepmind/formal-papers,
  TauCetiProject/TauCeti, GurdjieffTrader/lean-aportes, primaryhosting/brockian-mathematics,
  NOELOO6/lean-conjecture-proofs, mhogrefe/azurite and cslib-community/cslib-frontier (0 hits). No
  public Lean proof of parts 1 to 3 found.
-/

namespace OMA.S_mo_156595_c2

/-- The decomposition of `m` used in the post: `m = (t choose 2) + s` with `s < t`. -/
def TriRep (m t s : ℕ) : Prop := m = t.choose 2 + s ∧ s < t

/-- The value of the post's function on a decomposition: `(t choose 3) + (s choose 2)`. -/
def TriCount (t s : ℕ) : ℕ := t.choose 3 + s.choose 2

/-- The integer nearest to `sqrt (2 m)`, which is Hillier's `Round (Sqrt (2 N))`. -/
def rnd (m : ℕ) : ℕ := (Nat.sqrt (8 * m) + 1) / 2

theorem main :
    (∀ m : ℕ, ∃! p : ℕ × ℕ, TriRep m p.1 p.2) ∧
    (∀ m t s : ℕ, TriRep m t s → t = (Nat.sqrt (8 * m + 1) + 1) / 2) ∧
    (∀ m t s : ℕ, 0 < m → TriRep m t s →
        TriCount t s = (rnd m).choose 3 + (m - (rnd m).choose 2).choose 2) := by
  sorry

end OMA.S_mo_156595_c2
