-- corrects: oeis-a078901
import Mathlib

/-!
# A078901 : prime factors and square factors of the generalized Fermat numbers (k+1)^(2^m) + k^(2^m)

Source: https://oeis.org/A078901
Credit: @pankajarm

## The entry

Name: "Generalized Fermat numbers of the form (k+1)^2^m + k^2^m, with m>1." Comments (T. D. Noe):

"However, unlike the Fermat numbers (which are conjectured to be squarefree), these generalized Fermat
numbers are not necessarily squarefree for k > 1."

"By Legendre's theorem (Riesel, p. 165), the prime factors of a generalized Fermat number are of the
form 1 + f 2^(m+1) for some integer f."

## What is stated

This is BACKGROUND: the second comment in full, and a stronger form of the first. Everything is proved
for all `m ≥ 0`, which includes the range `m > 1` of the entry.

1. Every prime factor `p` of `(k+1)^(2^m) + k^(2^m)` has the form `1 + f 2^(m+1)`.
2. Conversely every prime `p` of that form occurs, even with its square: there are infinitely many `k`
   for which `p^2` divides `(k+1)^(2^m) + k^(2^m)`.
3. For every `m` there are infinitely many `k` for which `(k+1)^(2^m) + k^(2^m)` is not squarefree.

Not covered: the conjecture that the Fermat numbers (the case `k = 1`) are squarefree, which the entry
only mentions, and the coprimality of two terms with the same `k`.

## How it is settled

Clause 1: modulo `p` the quotient `(k+1)/k` has order exactly `2^(m+1)`, which divides `p - 1`.
Clause 2: let `b` be a non-residue modulo `p` and `p - 1 = 2^(m+1) c`. Then `g = b^c` satisfies
`g^(2^m) = -1` modulo `p`, and `u = g^p` satisfies the same modulo `p^2`. Since `u - 1` is invertible, `k`
can be chosen with `(k+1)/k = u` modulo `p^2`. Clause 3 takes any prime `p ≡ 1` modulo `2^(m+1)`.
The arguments are standard.

## Earlier work

The parent `statements/oeis-a078901.lean` states the coprimality remark and the existence of a single
term that is not squarefree. Issue 117025 by jswiergo, confirmed by K0-3A and tox5tox5, points out that
these are facts stated in the entry and that the only conjecture mentioned is another one. The present
statement is also no conjecture; clause 3 strengthens the second half of the parent from one example to
infinitely many `k` for each `m`, and clauses 1 and 2 are not in the parent. Examples of terms divisible
by `17^2` were given in that issue by both reviewers.
-/

namespace OMA.S_oeis_a078901_c2

/-- The generalized Fermat number `(k+1)^(2^m) + k^(2^m)`. -/
def genFermat (k m : ℕ) : ℕ := (k + 1) ^ 2 ^ m + k ^ 2 ^ m

theorem main :
    (∀ k m p : ℕ, p.Prime → p ∣ genFermat k m → ∃ f : ℕ, p = 1 + f * 2 ^ (m + 1)) ∧
    (∀ m p f : ℕ, p.Prime → p = 1 + f * 2 ^ (m + 1) →
      {k : ℕ | p ^ 2 ∣ genFermat k m}.Infinite) ∧
    (∀ m : ℕ, {k : ℕ | ¬ Squarefree (genFermat k m)}.Infinite) := by
  sorry

end OMA.S_oeis_a078901_c2
