-- corrects: mo-334475
import Mathlib

/-!
# MathOverflow 334475 (corrected edition): how many candidates reveal a factor of n = p q

Source: https://mathoverflow.net/questions/334475
Credit: @pankajarm

## The question

MathOverflow 334475 (user6671, 2019-06-21, Heuristic for lower bounding the time for integer
factorization?, score 2, 0 answers). The post states what it wants to prove: there is no simplified
algorithm which can factor integers in polynomial time, where a simplified algorithm A draws
numbers a_1, ..., a_t without replacement from an urn m_n, ..., M_n and tests whether
1 < gcd(a_i, n) < n, stopping at the first success. Writing N_n = M_n - m_n + 1 and letting d_n
count the k in that range with 1 < gcd(k, n) < n, the post asserts

  d_n is approximately N_n * (1/p + 1/q - 1/n)   for n = p q,

then takes the waiting time Y to be negatively hypergeometrically distributed with expectation
t = E[Y] = (N_n + 1) / (d_n + 1), and derives a contradiction from a polylogarithmic or
sub-exponential bound on t. It asks whether this heuristic is sound and useful. Gerry Myerson's
comments (2019-06-21) asked for a clear statement of the claim, which the post then added, and Emil
Jerabek (2019-06-22) noted the cross-post to cstheory. The site has no rewrite entry for this
problem, so the MathOverflow question is the text; it has no line saying what counts as a solution
and no answers.

## What the parent got wrong

`statements/mo-334475.lean` (Credit: @yhay81) states only the opening remark of the post, that n has
a nontrivial divisor if and only if some x has 1 < gcd(x, n) < n, and its own docstring says the
heuristic lower bound for simplified factorization algorithms is not stated. The flag of 2026-12-13
says the same. That equivalence is proved by the parent on main and is therefore not a conjunct
here: this edition proves the counting step that the post's argument rests on, and corrects it.

## What `main` states

`good n` is the set of candidates of a full period, k in 1, ..., n, with 1 < gcd(k, n) < n, that is
the candidates whose gcd with n reveals a factor; `bad n` is the complementary set of candidates in
the same range. For n = p q with p and q distinct primes, `main` is the conjunction of four
statements.

1. The exact count: the number of good candidates in a full period is exactly p + q - 2, stated
   without truncated subtraction as card (good (p q)) + 2 = p + q.
2. The complementary count: card (bad (p q)) + p + q = p q + 2, so exactly p q - p - q + 2 of the
   candidates of a full period reveal nothing.
3. The post's estimate evaluated exactly. With N_n = n = p q the post's expression
   N_n (1/p + 1/q - 1/n) equals p + q - 1, one more than the true count of part 1, while the
   expression with the coefficient of 1/n changed to 2 gives N_n (1/p + 1/q - 2/n) = p + q - 2, the
   exact count. Both identities are conjuncts of `main`. The post writes its expression as an
   approximation, so this difference of 1 does not contradict the post and does not affect its
   asymptotic conclusions; what `main` adds is the exact value and the coefficient that makes the
   formula exact over a full period.
4. A density bound: card (good (p q)) * p is at most 2 p q, that is the fraction of candidates of a
   full period that reveal a factor is at most 2 / p for the smaller prime p. A small fraction
   therefore requires both prime factors to be large, which is the balanced case p, q about the
   square root of n that the post singles out.

Scope: `main` answers the soundness of the counting step of the heuristic: over a full period the
count d_n is exactly p + q - 2, the post's approximate expression differs from it by exactly 1 and
becomes exact when the coefficient of 1/n is 2, and the fraction of useful candidates is at most 2
divided by the smaller prime factor. `main` does NOT prove any lower bound for any algorithm: it fixes no model of
computation, formalizes no expectation of the negative hypergeometric waiting time Y, and says
nothing about polynomial or sub-exponential time or about whether integer factorization is hard; it
says nothing about windows m_n, ..., M_n shorter than a full period (where the same counts hold only
up to a bounded error), nothing about n with more than two prime factors or with repeated factors,
and it does not settle the post's actual claim that no simplified algorithm factors in polynomial
time.

## Earlier work

The mathematics of `main` is elementary and classical; only the Lean formalization is ours.

- user6671 (the asker, 2019-06-21) stated the quantity d_n and the approximation that part 3
  corrects, and the balanced case p, q about the square root of n that part 4 reflects. The
  inclusion-exclusion count behind parts 1 and 2 (the multiples of p and of q in a full period,
  meeting only at n itself) is textbook elementary number theory, and part 4 is one line of
  arithmetic from part 1. No novelty is claimed for any of it; what is new here is only that these
  statements are now checked by Lean, and the exact value p + q - 2, which the post did not give.
- Gerry Myerson (comments, 2019-06-21) and Emil Jerabek (comment, 2019-06-22, the cross-post at
  cstheory.stackexchange.com/questions/44120) are the only other voices on the question; neither
  states or disputes the count, and the cstheory cross-post is named here for the reader. The
  question has no answers.
- Searches for earlier Lean work, run 2027-01-01 with `gh api search/code`: the queries
  gcd candidates reveal factor p q count (1 hit, the-omega-institute/omegamath ModuleSurface.lean,
  unrelated), Finset filter gcd Icc prime product cardinality (194 generic hits, the top ones
  google-deepmind/formal-papers Farey and Carmichael files, none on this count) and simplified
  factorization algorithm gcd urn (1 hit, google-deepmind/formal-papers-2011
  arxiv/1109.2503/.../CorollariesAndGcd.lean, unrelated), all with language:Lean. No formalization
  of parts 1 to 4 was found. Repository-scoped searches (gcd factorization candidates count
  repo:<r>) in google-deepmind/formal-papers (2 hits, both group theory),
  TauCetiProject/TauCeti (0), GurdjieffTrader/lean-aportes (0),
  primaryhosting/brockian-mathematics (4, none Lean on this topic),
  NOELOO6/lean-conjecture-proofs (1, an OEIS conjecture) and cslib-community/cslib-frontier (3).
  The one file worth naming is cslib-community/cslib-frontier
  CslibFrontier/Algorithms/Quantum/Shor.lean, which was opened and read: it formalizes Shor's
  algorithm, where one block finds a factor from gcd of a measured value with N, and states that
  factoring is solved with bounded error in polynomial time on a quantum computer. It does not
  state any of parts 1 to 4, and it is named here because it is public Lean on the same question
  the post is about, for a different (quantum) model. Upstream, no issue, pull request or commit
  mentions mo-334475-c2.
-/

namespace OMA.S_mo_334475_c2

/-- The candidates of a full period whose gcd with `n` reveals a factor. -/
noncomputable def good (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun k => 1 < Nat.gcd k n ∧ Nat.gcd k n < n

/-- The candidates of a full period that reveal nothing. -/
noncomputable def bad (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun k => ¬ (1 < Nat.gcd k n ∧ Nat.gcd k n < n)

theorem main :
    (∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → (good (p * q)).card + 2 = p + q) ∧
    (∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → (bad (p * q)).card + p + q = p * q + 2) ∧
    (∀ p q : ℕ, p.Prime → q.Prime → p ≠ q →
      ((p : ℚ) + q - 1 = (p * q) * (1 / p + 1 / q - 1 / (p * q)) ∧
        (p : ℚ) + q - 2 = (p * q) * (1 / p + 1 / q - 2 / (p * q)))) ∧
    (∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → p ≤ q → (good (p * q)).card * p ≤ 2 * (p * q)) := by
  sorry

end OMA.S_mo_334475_c2
