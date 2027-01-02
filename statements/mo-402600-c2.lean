-- corrects: mo-402600
import Mathlib

/-!
Efficient computation of "higher order" Jacobi symbols, https://mathoverflow.net/questions/402600
Credit: @pankajarm
Partial answer, the prime case: for a prime `p` and `a ≢ 0 (mod p)`, `a` is an `n`-th power
mod `p` if and only if `a ^ ((p - 1) / gcd(n, p - 1)) = 1` in `ZMod p` (generalized Euler
criterion; the question's case is `n = 2 ^ k`). One modular exponentiation decides it, so the
test runs in polynomial time with no recursion over square roots. Second part, after Stopple's
comment: the `±1` "is a 4th power mod 5" symbol is not multiplicative, since `2`, `4` and
`2 · 4` are all non-4th-powers mod 5. Composite `N` of unknown factorization is not covered.
-/

namespace OMA.S_mo_402600_c2

theorem main :
    (∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (a : ZMod p), a ≠ 0 →
      ((∃ x : ZMod p, x ^ n = a) ↔ a ^ ((p - 1) / Nat.gcd n (p - 1)) = 1)) ∧
    ((¬ ∃ x : ZMod 5, x ^ 4 = 2) ∧ (¬ ∃ x : ZMod 5, x ^ 4 = 4) ∧
      (¬ ∃ x : ZMod 5, x ^ 4 = 2 * 4)) := by
  sorry

end OMA.S_mo_402600_c2
