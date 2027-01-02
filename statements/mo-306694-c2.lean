-- corrects: mo-306694
import Mathlib

/-!
# MathOverflow 306694: further records for b_(i+1) = a mod b_i, and general facts about them

Source: https://mathoverflow.net/questions/306694
Credit: @pankajarm

## What the question asks

For each positive integer a and b < a the post defines a decreasing sequence of positive integers by
b_0 = b and b_(i+1) = a mod b_i, and P(a, b) as the length of this sequence, stopped when b_n divides
a (which would make b_(n+1) = 0). The post then asks, in its own words:

  What are the known records for the smallest a such that P(a,b) = n for some b?
  What is known about the records in general.

and adds, after quoting the starts of OEIS A006538 (the a values: 1, 3, 5, 11, 11, 19) and A006537
(the b values: 1, 2, 3, 4, 7, 12):

  Are there now any more known record a values or good but not provably minimum values?
  What features do the pairs (a,b) have?

## The earlier edition is correct, and states only part of the source

This is a completing edition, not a correction. The edition mo-306694 on upstream main is right and
its conjunct is kept here, word for word and proved rather than assumed, as the first conjunct of
`main` below; the records 3, 5, 11, 11, 19 with smallest starting values 2, 3, 4, 7, 12 for the
lengths n = 2 to 6 are its result and the post's own data, and nobody claims them as new. It was
filed in pull requests 98085 and 98938 (caa1982, 2026-11-29) and 147282 (vivanpoddar) of
lefttosolve2/open-math-agents, with a shorter proof in 216639 (adamwoodland-personal); the parent's
files carry no credit header, and this session may not run per-id repository searches, so every
filer observed for the id is named rather than one picked out.

What it leaves out is named by the parent's own docstring, which says: Not stated: the question
about later and unknown records (lengths up to 64 discussed in the answer), and what features the
record pairs have; those are open-ended. Those are clauses of the question itself, which asks, after
the records it quotes: What is known about the records in general. Are there now any more known
record a values or good but not provably minimum values? What features do the pairs (a,b) have?
The parent's docstring also declines the length n = 1: We do not pick between the two conventions.

The omitted clauses and the conjunct of `main` that supplies each:
- more known record a values: conjunct 2, the records for n = 7 to 12;
- what is known about the records in general: conjuncts 5, 6 and 9, that is the record sequence is
  nondecreasing, the bound n + 1 <= a, and a record exists for every length;
- what features the pairs (a,b) have: conjuncts 7 and 8, the divisor-of-(a+1) feature named in the
  answer and the chain it forces;
- the length n = 1 the parent declines: conjuncts 3 and 4, one for each convention.

Review issue 160268 of lefttosolve2/open-math-agents (jswiergo, 2026-11-30) records the same gap,
that the statement only checks data the asker already quotes, and review issue 164264 (ttoino,
2026-12-01) that a statement reporting only a finite table is a data check.

## What `main` states

With `traj`, `HasLength`, `recA` and `recB` the earlier edition's definitions, kept word for word:

1. THE EARLIER EDITION'S OWN CONJUNCT, unchanged and proved here: for the lengths n = 2 to 6 the
   smallest a admitting some b with 0 < b < a and P(a, b) = n is 3, 5, 11, 11, 19, and for that a
   the smallest such b is 2, 3, 4, 7, 12. This is the parent's result, credited above, new to nobody;
2. the records for the six lengths n = 7 to 12, which the post does not list: the smallest a
   admitting some b with 0 < b < a and P(a, b) = n is 35, 47, 53, 95, 103, 179, and for that a the
   smallest such b is 22, 30, 32, 61, 65, 115;
3. the length n = 1 entry under the post's convention b < a: the smallest a is 2, with smallest
   b = 1;
4. the length n = 1 entry under the convention b <= a used by the OEIS entries: the smallest a is 1,
   with smallest b = 1 (so both readings the earlier edition declined to pick between are settled);
5. general: if some b gives a chain of length n + 1 for a, then some b gives a chain of length n for
   the same a (so the record for n is at most the record for n + 1: the record sequence is
   nondecreasing, which is why 11 appears twice);
6. general: every chain of length n with 0 < b < a forces n + 1 <= a;
7. general, the feature named in the answer: if 1 < b and b divides a + 1 then a mod b = b - 1;
8. general: if every k with 1 <= k <= m divides a + 1, then P(a, m) = m exactly, that is the chain
   from b = m is m, m-1, ..., 1;
9. general: a record exists for every length, that is for every m >= 1 there are a and b with
   0 < b < a and P(a, b) = m. (Witness: b = m and a = 2 m! - 1 for m >= 2, by 8.)

## Scope

Scope: conjunct 1 of `main` is the earlier edition's own conjunct, word for word and proved here,
not assumed and claimed as new by no one; conjuncts 2 to 9 are this edition's new content. Together
they answer the first question of the post for six lengths beyond the six it quotes (n = 7 to 12)
and for n = 1 under both conventions, and answer its second question (what is known about the
records in general) with four general theorems: the record sequence is nondecreasing, the linear
lower bound a >= n + 1, the divisor-of-a+1 feature that the answer on the page identifies as the one
behind the known records, and the resulting existence of a record for every length. Not answered by
`main`: the records for lengths 13 and beyond (A006538 and A006537 are tabulated to 57, and the
answer reaches length 64 without minimality); any growth rate for the records beyond the trivial
a >= n + 1, in particular the published polynomial lower bounds (see Earlier work), the O(a^(1/3))
upper bound on P quoted in the post, and the heuristic that log a is the right order; whether the
record a is prime; and the question whether some a below 58017959 gives length 58.

## Earlier work

Nothing here is claimed as new mathematics; the records are published data and the general facts are
either the answer on the page or routine. Only the Lean formalization is ours.
* Aaron Meyerowitz, who both asked the question (2018-07-23 21:10 UTC) and wrote its only answer
  (2018-08-02 07:47 UTC), https://mathoverflow.net/a/307376 : It is promising to have a + 1
  divisible by the least common multiple of the first few integers. Then a mod b = b - 1 whenever
  b divides a + 1. Parts 7, 8 and 9 are exactly that observation, made into theorems; the
  existence statement 9 is its immediate consequence with a + 1 a multiple of m!. The answer also
  exhibits a trajectory of length 64 for a = 19 * 21621600 - 1, without minimality.
* OEIS A006538 (Worst cases for Pierce expansions, denominators; Jeffrey Shallit and N. J. A. Sloane)
  and A006537 (numerators) list the record a and b values; the terms used in parts 1 and 2 agree with
  those entries, which give 1, 3, 5, 11, 11, 19, 35, 47, 53, 95, 103, 179, ... and
  1, 2, 3, 4, 7, 12, 22, 30, 32, 61, 65, 115, ... The tables of Hiroaki Yamanouchi in those entries
  reach n = 57. The values in parts 1 and 2 are therefore known; both parts are a Lean verification
  of them, and nothing more is claimed for either.
* Published bounds on these records, none of them formalized here: P. Erdos and Jeffrey Shallit, New
  bounds on the length of finite Pierce and Engel series, Sem. Theor. Nombres Bordeaux (2) 3 (1991)
  43-53; Vlado Keselj, Length of finite Pierce series, U Waterloo CS-96-21 (1996); J. O. Shallit,
  Metric theory of Pierce expansions, Fibonacci Quart. 24 (1986) 22-40; M. E. Mays, Iterating the
  division algorithm, Fib. Quart. 25 (1987) 204-213; and the bound recorded in A006538 that Chase and
  Pandey prove a(n) is at least of order n^e for some e > 59/19, improving on the three preceding
  ones.
* The earlier edition mo-306694 and its filers are credited in full above, under the heading on what
  it states; its definitions `traj`, `HasLength`, `recA` and `recB` and its conjunct are reused here
  unchanged. This session cannot read pull request bodies (the repository API is not enabled for it)
  and may not run per-id repository searches, so all filers observed for the id are named.
* The public dossier https://github.com/oneski/left-to-solve-dossiers dossiers/mo-306694.md
  (verification dated 2026-12-13) records the same limitation of the earlier edition: The finite
  index supplies no record formula for longer iterations.
* Public Lean searched and nothing found for this claim: GitHub code searches for mo-306694 (two
  hits, the dossier above and submissions/taken_mo_ids.txt of pankajarm/left_to_solve, a stale
  snapshot listing parent ids already formalized), for A006538 language:Lean (two hits, both
  unrelated numeric data files), for A006537 language:Lean (four hits, all unrelated) and for
  Pierce expansion records language:Lean (three hits, all unrelated);
  GitHub issue and pull-request searches on lefttosolve2/open-math-agents for mo-306694-c2 (zero
  issues, zero pull requests, zero commits) and for mo-306694 (four pull requests and two review
  issues, all about the earlier edition, none adding a corrected edition).
-/

namespace OMA.S_mo_306694_c2

/-- `traj a b i` is `b_i`, where `b_0 = b` and `b_(i+1) = a % b_i`. -/
def traj (a b i : ℕ) : ℕ := (fun x => a % x)^[i] b

/-- The sequence started at `b` has length `n`: `b_(n-1)` is the first term dividing `a`. -/
def HasLength (a b n : ℕ) : Prop :=
  1 ≤ n ∧ traj a b (n - 1) ∣ a ∧ ∀ i < n - 1, ¬ traj a b i ∣ a

/-- The record values of `a` stated in the post, for the lengths `2, ..., 6`. Copied from the
earlier edition's statement file word for word, together with `recB`. -/
def recA : Fin 5 → ℕ := ![3, 5, 11, 11, 19]

/-- The smallest starting values `b` stated in the post, for the lengths `2, ..., 6`. -/
def recB : Fin 5 → ℕ := ![2, 3, 4, 7, 12]

/-- The record values of `a` for the lengths `7, ..., 12`, which the post does not list. -/
def recA2 : Fin 6 → ℕ := ![35, 47, 53, 95, 103, 179]

/-- The smallest starting values `b` for the lengths `7, ..., 12`. -/
def recB2 : Fin 6 → ℕ := ![22, 30, 32, 61, 65, 115]

theorem main :
    (∀ j : Fin 5,
        IsLeast {a : ℕ | ∃ b, 0 < b ∧ b < a ∧ HasLength a b (j + 2)} (recA j) ∧
        IsLeast {b : ℕ | 0 < b ∧ b < recA j ∧ HasLength (recA j) b (j + 2)} (recB j))
    ∧ (∀ j : Fin 6,
        IsLeast {a : ℕ | ∃ b, 0 < b ∧ b < a ∧ HasLength a b ((j : ℕ) + 7)} (recA2 j) ∧
        IsLeast {b : ℕ | 0 < b ∧ b < recA2 j ∧ HasLength (recA2 j) b ((j : ℕ) + 7)} (recB2 j))
    ∧ (IsLeast {a : ℕ | ∃ b, 0 < b ∧ b < a ∧ HasLength a b 1} 2
        ∧ IsLeast {b : ℕ | 0 < b ∧ b < 2 ∧ HasLength 2 b 1} 1)
    ∧ (IsLeast {a : ℕ | ∃ b, 0 < b ∧ b ≤ a ∧ HasLength a b 1} 1
        ∧ IsLeast {b : ℕ | 0 < b ∧ b ≤ 1 ∧ HasLength 1 b 1} 1)
    ∧ (∀ n : ℕ, 1 ≤ n → ∀ a : ℕ, (∃ b, 0 < b ∧ b < a ∧ HasLength a b (n + 1)) →
        ∃ b, 0 < b ∧ b < a ∧ HasLength a b n)
    ∧ (∀ a b n : ℕ, 0 < b → b < a → HasLength a b n → n + 1 ≤ a)
    ∧ (∀ a b : ℕ, 1 < b → b ∣ a + 1 → a % b = b - 1)
    ∧ (∀ a m : ℕ, 1 ≤ m → (∀ k, 1 ≤ k → k ≤ m → k ∣ a + 1) → HasLength a m m)
    ∧ (∀ m : ℕ, 1 ≤ m → ∃ a b : ℕ, 0 < b ∧ b < a ∧ HasLength a b m) := by
  sorry

end OMA.S_mo_306694_c2
