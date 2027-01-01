-- corrects: oeis-a228960
import Mathlib

/-!
# A228960: the conjectured recurrence of R. J. Mathar, with Bala's supercongruence

Source: https://oeis.org/A228960
Credit: @pankajarm

A228960: a(n) = [x^n] (1 + x + x^3 + x^4)^n (offset 1; data 1, 1, 4, 17, 51, 136, 393, ...).

The formula section of the entry (read on 2027-01-01) says:

  Conjecture: 3*n*(1661*n-1820) *(3*n-1) *(3*n-2) *a(n) +(1927258*n^4 -17091925*n^3 +50171975*n^2
  -59448794*n +24442440) *a(n-1) +12*(-705605*n^4 +6363374*n^3 -20228575*n^2 +27219817*n -13185456)
  *a(n-2) +54*(n-2) *(250934*n^3 -1892927*n^2 +4367836*n -3055963) *a(n-3) -486*(n-2)*(n-3)
  *(26090*n-34343) *(2*n-7) *a(n-4)=0. - R. J. Mathar, Sep 15 2013.
  From Peter Bala, Apr 15 2023: (Start)
  Conjecture 1: the supercongruence a(n*p^r) == a(n*p^(r-1)) (mod p^(2*r)) holds for positive
  integers n and r and all primes p >= 5. Cf. A350383.
  Conjecture 2: let k be a positive integer, m an integer and let f(x) = g(x)/h(x), where both g(x)
  and h(x) are finite products of cyclotomic polynomials. Then the same supercongruences hold, except
  for a finite number of primes p depending on f(x), for the sequence a_(k,m,f)(n) = [x^(k*n)] f(x)^(m*n).
  (End)

The problem text of the site asks to prove or disprove the recurrence for all n >= 4 (the main
question), with a(n) = [x^n](1 + x + x^3 + x^4)^n for n >= 0, and lists Bala's Conjectures 1 and 2
as further conjectures whose proofs are separate results.

Earlier edition. The edition oeis-a228960 (statement by @Volkopat, pull request 25784 of
lefttosolve2/open-math-agents, merged 2026-11-28; proof by @Volkopat, pull request 29934, merged
2026-11-29, shortened by @yongukpark, pull request 116319, merged 2026-11-30) states Bala's
Conjecture 1 only. It does not state the recurrence, which is the main question of the site. This
edition keeps the definition of a and the statement of Conjecture 1 of that edition word for word,
as the second conjunct of main; that conjunct is their result, not claimed as new here (the proof
file reuses their proof, with credit). What this edition adds is the first conjunct, the recurrence.
Conjecture 2 is left out: the site counts it as a separate result, and it is a statement about a
whole family of other sequences, not about A228960.

Earlier work. The recurrence is a conjecture of R. J. Mathar (Sep 15 2013), found by fitting terms.
The entry also has a recurrence of order 3 by Vaclav Kotesovec (Dec 27 2013), and Peter Bala
(Jun 15 2015) remarks there that Maple's sumrecursion command (Zeilberger's method) applied to
a(n) = Sum_k binomial(n,k) binomial(n,3k) gives Kotesovec's recurrence. So the method is classical
and the order 3 recurrence is derived in the entry; Mathar's order 4 recurrence itself is not derived
there. This edition proves Mathar's recurrence in Lean by creative telescoping, with a certificate
computed for it. I searched the issues and pull requests of lefttosolve2/open-math-agents for
a228960 (review issue 338280 by Cameron-Lyons, 2026-12-23, is about Conjecture 1: it cites proofs in
public notes by rbajaj5, 29 July 2026, and R. Blanco Gomez, Zenodo 23430779, 17 October 2026; open
pull request 274319 by tibbar213 shortens the proof of Conjecture 1), GitHub code in Lean for A228960
and for the coefficients 1927258 and 17091925, and the Lean collections of chalu72,
falker47/oeis-recurrences, NOELOO6/lean-conjecture-proofs and Millillion/math (whose README lists Lean theorems for
Bala's Conjectures 1 and 2 of this entry, not for the recurrence). I found no Lean proof of the
recurrence.

Conventions:
* a(n) is an integer, defined as Polynomial.coeff of the n-th power of the integer polynomial
  1 + X + X^3 + X^4, as in the earlier edition. It is defined for all n >= 0, with a(0) = 1; the
  recurrence at n = 4 uses a(0) (its coefficient there is not zero), as the site text says.
* The recurrence is stated in ℤ, for every natural number n >= 4, with the coefficients exactly as
  printed; a (n - k) uses natural number subtraction, which is exact since k <= 4 <= n.
* Conjecture 1 is Int.ModEq modulo p^(2*r) in ℤ, for n >= 1, r >= 1, p prime with p >= 5.
-/

namespace OMA.S_oeis_a228960_c2

open Polynomial

/-- a(n) = [x^n] (1 + x + x^3 + x^4)^n. -/
noncomputable def a (n : ℕ) : ℤ :=
  ((1 + X + X ^ 3 + X ^ 4 : ℤ[X]) ^ n).coeff n

/-- Mathar's recurrence for all n ≥ 4 (new here), and Bala's Conjecture 1 (the earlier edition). -/
theorem main :
    (∀ n : ℕ, 4 ≤ n →
      3 * (n : ℤ) * (1661 * n - 1820) * (3 * n - 1) * (3 * n - 2) * a n
        + (1927258 * (n : ℤ) ^ 4 - 17091925 * n ^ 3 + 50171975 * n ^ 2 - 59448794 * n
            + 24442440) * a (n - 1)
        + 12 * (-705605 * (n : ℤ) ^ 4 + 6363374 * n ^ 3 - 20228575 * n ^ 2 + 27219817 * n
            - 13185456) * a (n - 2)
        + 54 * ((n : ℤ) - 2) * (250934 * n ^ 3 - 1892927 * n ^ 2 + 4367836 * n - 3055963)
            * a (n - 3)
        - 486 * ((n : ℤ) - 2) * ((n : ℤ) - 3) * (26090 * n - 34343) * (2 * n - 7) * a (n - 4)
        = 0) ∧
    (∀ n r p : ℕ, 1 ≤ n → 1 ≤ r → p.Prime → 5 ≤ p →
      a (n * p ^ r) ≡ a (n * p ^ (r - 1)) [ZMOD ((p : ℤ) ^ (2 * r))]) := by
  sorry

end OMA.S_oeis_a228960_c2
