-- corrects: oeis-a338776
import Mathlib

/-!
# A338776: the Goldbach implication, and Luschny's comparison of a(n) with A002375(n)

Source: https://oeis.org/A338776 (OEIS Foundation, CC BY-SA 4.0)
Credit: @pankajarm

A338776 (Peter Luschny, Nov 08 2020): a(n) = card(GB(2*n)), where a prime p is gb-associated with
m if sqrt(m) < p <= m/2 and no prime q <= sqrt(m) divides p*(p - m).

The site's problem and the earlier edition. The site's problem is the entry's comment If a(n) > 0
for n >= 3 then Goldbach's conjecture is true, as the earlier edition oeis-a338776 states it
(statement by @ceejcake, pull request 47423; first proof by @ceejcake, pull request 47651; the
proof on the upstream branch is the shorter one by @adamwoodland-personal, pull request 85340).
That edition fully solves the site's stated problem. The first conjunct of `main` below is that
edition's `main`, word for word; it is not new here, and its proof in this pair is the proof of
pull request 85340, copied with the namespace changed. The site's review entry
community_review.known.oeis-a338776 (issue 170184, reporter jswiergo, confirmed by Cameron-Lyons,
CydeWeys and dchaplinsky) notes that this comment is an immediate remark with its reason.

The addition, from the OEIS entry and not part of the site's problem. The formula section of the
entry (read on 2027-01-01 from the oeisdata copy) has these two lines, unsigned (so by convention
the entry author's, Peter Luschny; the entry gives no separate date for them):

  a(n) <= A002375(n).
  a(n) = A002375(n) <=> n in A244408 (for n >= 2).

The entry gives them as facts (formula lines, not marked as conjectures) and gives no proof. I
found no earlier proof or Lean statement of them; I did not search the literature, so nothing here
claims they were open. New here means only: not in the earlier edition. The second and third
conjuncts of `main` state them. The argument: the parent's observation that for p in GB(2n) the
complement 2n - p is prime gives an injection of GB(2n) into the decompositions counted by
A002375(n); the converse, that an odd prime p <= n with 2n - p prime and p^2 > 2n lies in GB(2n),
is proved here, so GB(2n) is exactly the set of smaller parts above sqrt(2n), which gives both
lines. How much is new beyond the parent's observation: the inequality alone is a direct corollary
of it; the equivalence needs the converse inclusion above, the even prime 2 (which occurs only in
4 = 2 + 2), the passage to the smaller part when p > n, and the equality of a subset with a set of
the same size, about 70 lines of the proof.

Readings that are this edition's own (not in the entry):
* A002375(n), named in the entry, is defined in its own entry as the number of decompositions of 2n
  into an unordered sum of two odd primes; here it is the number of primes p with p <= n, p odd,
  such that 2n - p is an odd prime; offset 1 as in that entry, and the definition gives 0 at n = 0.
* n in A244408: A244408 lists even numbers 2k, so this edition reads the literal n as the even
  number 2n (at n = 2, a(2) = A002375(2) = 0 and 4 is the first term of A244408, while 2 is not a
  term at all). This is a correction of the entry's wording, made here.
* A244408 is defined in its own entry as the even numbers 2k such that the smallest prime p with
  p + q = 2k, q prime, is at least sqrt(2k). This edition states that condition universally: every
  prime p <= 2n with 2n - p prime satisfies 2n <= p^2. When 2n is a sum of two primes this is the
  same condition. If 2n were not a sum of two primes (a counterexample to Goldbach; none exists below
  4*10^18) the universal form holds vacuously and a(n) = A002375(n) = 0, so the equivalence as stated
  is the one that holds; with an existential reading the equivalence would fail exactly at such a
  counterexample, which the entry does not contemplate.

Entry claims left out: none. The entry's other lines are the definition, the Goldbach comment (the
first conjunct), examples and programs.

Conventions: as in the earlier edition. The sequence has offset 0; `Nat.sqrt` is used for the real
square root conditions (equivalent for natural numbers); the divisibility is in `ℤ`. Part 2 of the
first conjunct is the claim as written: if `a n > 0` for all `n ≥ 3`, then every even number `≥ 4`
is a sum of two primes (`4 = 2 + 2` is not covered by the hypothesis, since `2 * n ≥ 6`).
-/

namespace OMA.S_oeis_a338776_c2

/-- `GB m` is the set of primes `p` with `sqrt(m) < p ≤ m/2` such that no prime `q ≤ sqrt(m)`
divides `p * (p - m)`. -/
def GB (m : ℕ) : Finset ℕ :=
  (Finset.Icc (Nat.sqrt m + 1) (m / 2)).filter fun p =>
    p.Prime ∧ ∀ q ∈ Finset.range (Nat.sqrt m + 1), q.Prime →
      ¬ ((q : ℤ) ∣ (p : ℤ) * ((p : ℤ) - (m : ℤ)))

/-- `a n` is the number of elements of `GB (2 * n)`. -/
def a (n : ℕ) : ℕ := (GB (2 * n)).card

/-- A002375(n): the number of decompositions of `2n` into an unordered sum of two odd primes. -/
def A002375 (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter fun p => p.Prime ∧ p ≠ 2 ∧ (2 * n - p).Prime ∧ 2 * n - p ≠ 2).card

/-- The condition of A244408 for the even number `m`: every prime `p` with `m - p` prime has
`p ≥ sqrt(m)`, that is `m ≤ p ^ 2`. -/
def InA244408 (m : ℕ) : Prop :=
  ∀ p : ℕ, p ≤ m → p.Prime → (m - p).Prime → m ≤ p ^ 2

/-- The earlier edition's claim (word for word): if `a n > 0` (for `n ≥ 3`) then `2 * n` is a sum
of two primes; hence, if `a n > 0` for all `n ≥ 3`, Goldbach's conjecture holds. Then Luschny's
two formula lines of A338776. -/
theorem main :
    ((∀ n : ℕ, 3 ≤ n → 0 < a n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n) ∧
      ((∀ n : ℕ, 3 ≤ n → 0 < a n) →
        ∀ m : ℕ, 4 ≤ m → Even m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m)) ∧
    (∀ n : ℕ, a n ≤ A002375 n) ∧
    (∀ n : ℕ, 2 ≤ n → (a n = A002375 n ↔ InA244408 (2 * n))) := by
  sorry

end OMA.S_oeis_a338776_c2
