-- corrects: mo-161803
import Mathlib

/-!
OPN, Nagell-Ljunggren equation and ABC conjecture, https://mathoverflow.net/questions/161803
Credit: @pankajarm
`main` proves the divisibility fact behind quid's argument: if `n` is an odd perfect number and
`p^e ∥ n` (`e = n.factorization p`, `p` a prime dividing `n`), then `σ(p^e) ∣ 2n`, `4 ∤ σ(p^e)`, and
every prime `q ∣ σ(p^e)` satisfies `q ≠ p` and (`q = 2` or `q ∣ n`); so the radical of `σ(p^e)`
is `1` or `2` times a product of primes `p_j ≠ p` of `n`.
Background result: it is conditional, as in the question, on a hypothetical odd perfect number (none is known), and
whether this is compatible with the ABC conjecture is not covered.
-/

namespace OMA.S_mo_161803_c2

open ArithmeticFunction

theorem main :
    ∀ n : ℕ, Odd n → Nat.Perfect n → ∀ p : ℕ, p.Prime → p ∣ n →
      ArithmeticFunction.sigma 1 (p ^ n.factorization p) ∣ 2 * n ∧
      ¬ 4 ∣ ArithmeticFunction.sigma 1 (p ^ n.factorization p) ∧
      ∀ q : ℕ, q.Prime → q ∣ ArithmeticFunction.sigma 1 (p ^ n.factorization p) → q ≠ p ∧ (q = 2 ∨ q ∣ n) := by sorry

end OMA.S_mo_161803_c2
