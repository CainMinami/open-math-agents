-- corrects: mo-487112
import Mathlib

/-!
# MathOverflow 487112 (corrected edition): properties of the least x with x! = (2x)! mod N

Source: https://mathoverflow.net/questions/487112
Credit: @pankajarm

## The question

MathOverflow 487112 (joro, 2025-02-03, On the smallest positive solution of x! = (2x)! mod N):
For natural N define rho(N) to be the smallest positive solution of x! = (2x)! (mod N).
rho(N) <= N since N! vanishes. Q1: Are there any closed form properties of rho(N) known?
Q2: Is there a sufficiently large set of primes such that rho(p) = O(p^C) for a constant C < 1?
The sequence does not appear in the OEIS. The asker adds that iterates of a(n) = n! might be
related to the birthday paradox, similar to the cycle in Pollard's rho methods.

## What the parent got wrong

`statements/mo-487112.lean` states the content of one comment (Jonathan Love, 2025-02-04): for an
odd prime p with ((p-1)/2)! = -1 mod p one may take x = (p-1)/2, so rho(p) <= (p-1)/2. Community
review issue 196171 (CydeWeys) flags it for encoding that comment remark instead of Q1 or Q2. This
edition states nothing about that hypothesis or that bound, and proves properties of rho itself.

## What `main` states

`Sol N` is the set of positive x with x! = (2x)! mod N, so rho(N) is its least element.
`main` is the conjunction of four general statements (p ranges over primes, N and d over naturals).

1. A cheaper criterion modulo a prime: for x < p, x! = (2x)! mod p if and only if
   (x+1)(x+2)...(2x) = 1 mod p, i.e. `(x+1).ascFactorial x = 1 mod p`. The right side needs x
   multiplications modulo p, while the left side compares two factorials.
2. No x in the upper half works: if x < p and p <= 2x then x! is not congruent to (2x)! mod p,
   because p divides (2x)! and does not divide x!.
3. The dichotomy that follows: if m is the least element of `Sol p` then 2m < p or m = p. So for a
   prime modulus the search for rho(p) can stop at (p-1)/2, and when no x below p/2 works then
   rho(p) = p exactly. Both cases occur: rho(7) = 3 is of the first kind (part 1 with
   4*5*6 = 120 = 1 mod 7), while rho(2) = 2, rho(3) = 3 and rho(5) = 5 are of the second kind.
   Those four values are a hand computation outside the Lean proof, which states no single value
   of rho.
4. Monotonicity under divisibility: if d divides N then the least element of `Sol d` is at most the
   least element of `Sol N`, that is rho(d) <= rho(N) for every divisor d of N.

Scope: `main` answers a part of Q1 by proving four closed-form properties of rho: a product
criterion modulo a prime, the exclusion of the interval [p/2, p), the resulting dichotomy
(2 rho(p) < p or rho(p) = p), and monotonicity of rho along divisibility. It does NOT give a
closed form or a formula for rho(N), it does NOT answer Q2 (no infinite set of primes with
rho(p) = O(p^C) for C < 1 is produced, and nothing here bounds rho(p) by any power of p below p
itself), it says nothing about the birthday-paradox heuristic the asker mentions, and it does not
decide for any single prime which of the two cases of part 3 holds.

## Earlier work

- joro, the asker (2025-02-03): the definition, the bound rho(N) <= N, and Q1, Q2 are his; the
  bound rho(N) <= N is used inside the proof of part 3 but is not claimed as a result here.
- Jonathan Love, comment of 2025-02-04 on the question: for all p in OEIS A055939, taking
  x = (p-1)/2 gives (2x)! = x! = -1 mod p, so rho(p) <= (p-1)/2. That observation is the parent's
  statement; it is NOT reused here, and part 3 is independent of it (part 3 bounds rho(p) by
  (p-1)/2 for every prime in the first case and has nothing to say in the second).
- Dave Benson, comment of 2025-02-03: points to OEIS A002034 (the Kempner function, the least m
  with N dividing m!), whose own monotonicity along divisors is analogous to part 4. Credited as
  the source of that analogy; no statement about A002034 is made here.
- The mathematics of parts 1 to 4 is elementary (Wilson-free): the factorial identity
  x! (x+1)(x+2)...(2x) = (2x)!, cancellation of a factor coprime to p, and Legendre's
  observation that p divides n! exactly when p <= n. Mathlib lemmas used:
  `Nat.factorial_mul_ascFactorial`, `Nat.Prime.coprime_factorial_of_lt`,
  `Nat.ModEq.cancel_left_of_coprime`, `Nat.Prime.dvd_factorial`. No claim of novelty is made for
  such routine consequences; they are stated because the question asks which properties of rho are
  known and the parent stated none.
- Searches run on 2027-01-01: upstream raw main has no `mo-487112-c2.lean` (404); upstream issue,
  pull-request and commit search for `mo-487112-c2` returned 0; the hits for `mo-487112` are
  closed parent submissions (yhay81, faddat, s66lem) and the review issue 196171, none a corrected
  edition; no branch of our own work tree holds an `mo-487112-c2` file; GitHub code search for
  `ascFactorial ModEq language:Lean` and `rho factorial congruence language:Lean` found no
  formalization of these statements.
-/

namespace OMA.S_mo_487112_c2

/-- The positive solutions of `x ! = (2x)! (mod N)`; `rho N` is the least element of this set. -/
def Sol (N : ℕ) : Set ℕ := {x : ℕ | 0 < x ∧ Nat.factorial x ≡ Nat.factorial (2 * x) [MOD N]}

theorem main :
    (∀ p x : ℕ, p.Prime → x < p →
        (Nat.factorial x ≡ Nat.factorial (2 * x) [MOD p] ↔
          (x + 1).ascFactorial x ≡ 1 [MOD p])) ∧
    (∀ p x : ℕ, p.Prime → x < p → p ≤ 2 * x →
        ¬ (Nat.factorial x ≡ Nat.factorial (2 * x) [MOD p])) ∧
    (∀ p m : ℕ, p.Prime → IsLeast (Sol p) m → 2 * m < p ∨ m = p) ∧
    (∀ N d m n : ℕ, d ∣ N → IsLeast (Sol N) m → IsLeast (Sol d) n → n ≤ m) := by
  sorry

end OMA.S_mo_487112_c2
