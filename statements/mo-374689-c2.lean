-- corrects: mo-374689
import Mathlib

/-!
Sum of Fibonacci sequence evaluated at a Dirichlet character, https://mathoverflow.net/questions/374689
Credit: @Harry-Jing

The source asks: for the Fibonacci sequence `F_n` and a non-principal primitive Dirichlet character `χ`, is there
always an index `n` with `χ(F_n) ∉ {0, 1}`?  In that generality the question is still open (for Legendre symbols it
would follow from a conjecture of Z.-W. Sun quoted in the thread, OEIS A241568).

This edition is a PARTIAL ANSWER (a definite part that the thread settles), not the question itself.  It states the
result proved in the thread by Uwe Stroinski, https://mathoverflow.net/a/391207, in the generality of that answer.
Let `χ` be any Dirichlet character of modulus `k ≥ 1` (primitive or not) with `χ(-1) ≠ 1`, and let `α(k)` be the rank
of apparition of `k`, the smallest index `n > 0` with `k ∣ F_n`.
* First part: if `α(k)` is odd, then `χ(F_{α(k)-1}) ∉ {0, 1}`.
* Second part: if the modulus is a prime `p`, then with no condition on `α(p)` one of the two indices
  `n = α(p) - 1`, `n = α(p) - 2` has `χ(F_n) ∉ {0, 1}`.  (The answer says that for prime modulus the restriction on
  `α` can be dropped because `F_{α-1} ≡ -1` or `F_{α-2} ≡ -1`; the index `α - 1` alone does not always work, for
  example `p = 11`, `α = 10`, `F_9 = 34 ≡ 1`, so the statement names both indices.)
A character with `χ(-1) ≠ 1` is automatically non-principal, so both parts give instances of a positive answer to the
question.

What the earlier statement got wrong: it allowed modulus `k = 0`, where `ZMod 0 = ℤ` and a sign character on the
units of `ℤ` refutes the claim, which is an artifact and not a Dirichlet character of positive modulus.  Here the
modulus is positive (`0 < k`, respectively `p` prime).

NOT covered: even characters (`χ(-1) = 1`, in particular all quadratic characters modulo primes `p ≡ 1 mod 4`);
composite moduli whose rank of apparition is even; the version that ignores finitely many characters of each order;
Lucas sequences other than Fibonacci.  The question for all non-principal primitive characters remains open.

Conventions: `F_n` is `Nat.fib n` (`F_0 = 0`, `F_1 = 1`), reduced into `ZMod k`; a Dirichlet character of modulus `k`
is `χ : DirichletCharacter ℂ k`; `χ (-1)` is its value at `-1 : ZMod k`.  In the first part `α(k)` is odd, hence
positive, so the natural-number subtraction `α(k) - 1` is the true predecessor; the second part avoids subtraction by
writing `n + 1 = α(p)` or `n + 2 = α(p)`.
-/

namespace OMA.S_mo_374689_c2

/-- The rank of apparition `α(k)`: the smallest index `n > 0` such that `k ∣ F_n`.  Such an index exists for every
`k > 0`; for `k = 0` the set is empty and the value is the junk value `0`, which `main` never uses. -/
noncomputable def rankOfApparition (k : ℕ) : ℕ :=
  sInf {n : ℕ | 0 < n ∧ k ∣ Nat.fib n}

theorem main :
    (∀ (k : ℕ) (χ : DirichletCharacter ℂ k), 0 < k → Odd (rankOfApparition k) → χ (-1) ≠ 1 →
      χ (Nat.fib (rankOfApparition k - 1) : ZMod k) ≠ 0 ∧
        χ (Nat.fib (rankOfApparition k - 1) : ZMod k) ≠ 1) ∧
    (∀ (p : ℕ) (χ : DirichletCharacter ℂ p), p.Prime → χ (-1) ≠ 1 →
      ∃ n : ℕ, (n + 1 = rankOfApparition p ∨ n + 2 = rankOfApparition p) ∧
        χ (Nat.fib n : ZMod p) ≠ 0 ∧ χ (Nat.fib n : ZMod p) ≠ 1) := by sorry

end OMA.S_mo_374689_c2
