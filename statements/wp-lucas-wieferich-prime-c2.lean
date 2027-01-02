-- corrects: wp-lucas-wieferich-prime
import Mathlib

/-!
# Infinitely many Lucas–Wieferich primes for every pair (a, -1)

Source: Wikipedia, List of unsolved problems in mathematics, prime numbers: "For any given integer a
> 0, are there infinitely many Lucas–Wieferich primes associated with the pair (a, −1)?". The
definition is in the article "Wieferich prime", section "Lucas–Wieferich primes": such a prime for
the pair (P, Q) is "a prime p coprime to P² - 4Q such that U_{p-ε}(P, Q) ≡ 0 (mod p²)", where U is
the Lucas sequence of the first kind and ε is the Legendre symbol of P² - 4Q modulo p.

**What was wrong.** The earlier definition asked only that p divides U_{p-ε}. Every odd prime p that
does not divide P² - 4Q has this property, so the statement was a classical fact.

**What changed.** The definition asks that p² divides U_{p-ε} and that p does not divide P² - 4Q, as
in the source.

Notes.
* For the pair (a, -1) the sequence is U_0 = 0, U_1 = 1, U_{n+2} = a U_{n+1} + U_n, and P² - 4Q = a²
  + 4. For a > 0 this is never a square.
* The prime 2 is left out, since the Legendre symbol is defined for odd primes. One prime does not
  change whether the set is infinite.
* a = 1 is the question whether there are infinitely many Wall–Sun–Sun primes, where no example is
  known. For a = 2 the primes 13 and 31 are examples.
* The source asks a question. `main` is the positive answer.
-/

namespace OMA.S_wp_lucas_wieferich_prime_c2

/-- The Lucas sequence `U(a, -1)`: `U 0 = 0`, `U 1 = 1`, `U (n + 2) = a * U (n + 1) + U n`. -/
def lucasU (a : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => a * lucasU a (n + 1) + lucasU a n

/-- `p` is an odd Lucas–Wieferich prime for `(a, -1)`: it does not divide `D = a ^ 2 + 4`, and
`p ^ 2` divides `U` at the index `p - (D / p)`, with the Legendre symbol `(D / p) = 1` or `-1`. -/
def IsLucasWieferichPrime (a : ℤ) (p : ℕ) : Prop :=
  p.Prime ∧ p ≠ 2 ∧ ¬ (p : ℤ) ∣ a ^ 2 + 4 ∧
    (p : ℤ) ^ 2 ∣ lucasU a ((p : ℤ) - jacobiSym (a ^ 2 + 4) p).toNat

/-- For every integer `a > 0` there are infinitely many Lucas–Wieferich primes for `(a, -1)`. -/
theorem main : ∀ a : ℤ, 0 < a → {p : ℕ | IsLucasWieferichPrime a p}.Infinite := by
  sorry

end OMA.S_wp_lucas_wieferich_prime_c2
