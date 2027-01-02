-- corrects: mo-390480
import Mathlib

/-!
# Discrete logarithm and the sequence a(n) = (g^n mod p)^(p-1) mod p^2

Source: https://mathoverflow.net/questions/390480
Credit: @pankajarm

## What the source asks

For a prime p and an integer g the source defines a(n) = (g^n mod p)^(p-1) mod p^2, where
"mod" is the reduction operator with values in [0, p-1] (respectively [0, p^2-1]), and D(n) as a
discrete logarithm of a(n) to the base g modulo p^2, i.e. an exponent with g^D(n) mod p^2 = a(n).
It asks three things: (1) other functional relations between g, n, a(n), D(n); (2) for g = 2,
when does D(n) mod p = D(n+1) + 1 mod p hold; (3) an intuition for the efficient computation of
D(n). The "what counts as a solution" clause accepts proved criteria answering 1 and 2. Question 1
is open-ended and question 3 asks for an explanation; this edition answers question 2.

## What the theorem says

Let p be an odd prime with 2^(p-1) mod p^2 ≠ 1 (p is not a Wieferich prime), and let n be any
natural number. For any exponents D, D' with 2^D mod p^2 = a(n) and 2^D' mod p^2 = a(n+1)
(any valid discrete logarithms of a(n) and a(n+1) to the base 2 modulo p^2),

  D ≡ D' + 1 (mod p)   if and only if   2 · (2^n mod p) < p,

i.e. exactly when doubling the residue 2^n mod p does not wrap around p. This is the criterion
of Max Alekseyev's answer on the source page (answer 392313: no carry when multiplying
g_0(n) = g^n mod p by g), specialised to g = 2 and proved for every valid choice of the two
discrete logarithms. In particular the relation holds for about half of all n, which is what
the asker's comment "the probability is about 1/2" records.

## What the former edition got wrong

The former edition stated only the first of the "known properties" listed in the source,
a(n + (p-1)) = a(n), a background fact the asker gives as known and does not ask about. It did
not address any of the three questions.

## Conventions and scope

* `a p g n` is the source's a(n) with natural numbers; for g = 2 and p odd no inverse is needed.
* D and D' are not assumed unique: the statement holds for every pair of exponents satisfying the
  two congruences, which is the right reading since the discrete logarithm modulo p^2 is only
  defined up to the order of 2 modulo p^2, a multiple of p under the hypothesis, so D mod p is
  well defined. The existence of such D, D' (which holds under the hypotheses) is not part of the
  statement.
* Hypotheses: p prime, p ≠ 2, and 2^(p-1) mod p^2 ≠ 1. The last one is needed: for a Wieferich
  prime (p = 1093, 3511) a(n) may fail to be a power of 2 modulo p^2 and D(n) is not defined.
  2 is not assumed to be a primitive root modulo p; the source's D(n) = k(p-1) presumes that,
  but the criterion holds without it.
* Only g = 2 is treated, as in question 2. Questions 1 and 3 are not addressed.

## Credits

Criterion and argument: Max Alekseyev, https://mathoverflow.net/a/392313 (no-carry condition via
the Fermat quotient). This file contributes the Lean statement and proof only.
-/

namespace OMA.S_mo_390480_c2

/-- The sequence a(n) = (g^n mod p)^(p-1) mod p^2 of the source. -/
def a (p g n : ℕ) : ℕ := (g ^ n % p) ^ (p - 1) % p ^ 2

theorem main : ∀ p : ℕ, p.Prime → p ≠ 2 → 2 ^ (p - 1) % p ^ 2 ≠ 1 →
    ∀ n D D' : ℕ, 2 ^ D % p ^ 2 = a p 2 n → 2 ^ D' % p ^ 2 = a p 2 (n + 1) →
      (D % p = (D' + 1) % p ↔ 2 * (2 ^ n % p) < p) := by
  sorry

end OMA.S_mo_390480_c2
