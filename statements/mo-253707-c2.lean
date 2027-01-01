-- corrects: mo-253707
import Mathlib

/-!
Counting primes p ≤ x with constraints on the prime divisors of p-1, https://mathoverflow.net/questions/253707
Credit: @pankajarm
`¬ IsSquare (q : ZMod p)` says `(q/p) = -1`. Proved for a fixed prime `q`:
(1) for every constant `z` there are infinitely many primes `p` with `(q/p) = -1` and every odd prime divisor of `p-1`
greater than `z` (from Dirichlet's theorem and quadratic reciprocity);
(2) what the condition of Lemma 1 gives: if `p ≤ x`, `(q/p) = -1`, `ε < 1/20` and every odd prime divisor of `p-1`
exceeds `x^(1/4-ε)`, then `p-1` has at most 4 odd prime factors counted with multiplicity, and `q` is a primitive root
mod `p` iff `q^((p-1)/ℓ) ≠ 1` mod `p` for each of these primes `ℓ`.
This is a partial answer: the threshold in (1) is fixed, and the lower bound `c x / log² x` of Lemma 1 (Iwaniec's
sieve, with threshold `x^(1/4-ε)`) is not covered.
-/

namespace OMA.S_mo_253707_c2

theorem main : ∀ q : ℕ, q.Prime →
    (∀ z : ℕ, {p : ℕ | p.Prime ∧ ¬ IsSquare (q : ZMod p) ∧
      ∀ l : ℕ, l.Prime → l ≠ 2 → l ∣ p - 1 → z < l}.Infinite) ∧
    (∀ (x ε : ℝ) (p : ℕ), ε < 1 / 20 → p.Prime → (p : ℝ) ≤ x → ¬ IsSquare (q : ZMod p) →
      (∀ l : ℕ, l.Prime → l ≠ 2 → l ∣ p - 1 → x ^ (1 / 4 - ε) < l) →
      ((p - 1).primeFactorsList.filter (fun l => l ≠ 2)).length ≤ 4 ∧
      (orderOf (q : ZMod p) = p - 1 ↔
        ∀ l : ℕ, l.Prime → l ≠ 2 → l ∣ p - 1 → (q : ZMod p) ^ ((p - 1) / l) ≠ 1)) := by sorry

end OMA.S_mo_253707_c2
