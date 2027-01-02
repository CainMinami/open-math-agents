-- corrects: mse-3626667
import Mathlib

/-!
If $q^k n^2$ is an odd perfect number with special prime $q$, then $k \neq 1$ (MSE version),
https://math.stackexchange.com/questions/3626667
Credit: @Harry-Jing

The source (J. A. B. Dris, a solution-verification question) takes an odd perfect number
N = q^k n^2 in Euler's form (q prime, q = k = 1 mod 4, gcd(q, n) = 1), assumes the equation
gcd(sigma(q^k), sigma(n^2)) = i(q) = gcd(n^2, sigma(n^2)), where i(q) = sigma(n^2) / q^k,
and argues that then k = 1 is impossible (the post combines the equation with the inequality
q < n of P. A. Brown, arXiv:1602.01591). The title claim, k is never 1, is the opposite of the
Descartes-Frenicle-Sorli conjecture (k = 1 always) and is open: the comment by Conrad points out that the
derivation of the assumed equation in the linked question is wrong, and the opening note of the
post says that the equation holds exactly when gcd(n, sigma(n^2)) = gcd(n^2, sigma(n^2)).

This edition is a PARTIAL answer (kind B): it states exactly what the argument of the post
establishes, namely the conditional theorem. If N = q^k n^2 is an odd perfect number in Euler's
form and the equation of the post, gcd(sigma(q^k), sigma(n^2)) = gcd(n^2, sigma(n^2)), holds
(the middle term i(q) always equals the right-hand side), then k is not 1. The result is the
one of the post by Dris; no inequality such as q < n is assumed here, so a proof has to supply
that step itself.

The earlier statement dropped the perfect number altogether and took Brown's conclusion q < n
and the divisibility as bare hypotheses, which left a two-line inequality.

NOT covered: whether the assumed equation holds for an odd perfect number (unknown), hence the
unconditional claim k is not 1 of the title (open); the equivalence with
gcd(n, sigma(n^2)) = gcd(n^2, sigma(n^2)) stated in the opening note. No odd perfect number is
known, so nobody knows whether the hypotheses can be satisfied at all; this is inherent to
the source.

Conventions: sigma is the sum of divisors, ArithmeticFunction.sigma 1; perfect is Nat.Perfect
(the proper divisors sum to the number); N odd is expressed by Odd n, since q = 1 mod 4 is odd;
gcd(q, n) = 1 is Nat.Coprime q n.
-/

namespace OMA.S_mse_3626667_c2

theorem main : ∀ q k n : ℕ, q.Prime → q % 4 = 1 → k % 4 = 1 → Nat.Coprime q n → Odd n →
    Nat.Perfect (q ^ k * n ^ 2) →
    Nat.gcd (ArithmeticFunction.sigma 1 (q ^ k)) (ArithmeticFunction.sigma 1 (n ^ 2)) =
      Nat.gcd (n ^ 2) (ArithmeticFunction.sigma 1 (n ^ 2)) →
    k ≠ 1 := by sorry

end OMA.S_mse_3626667_c2
