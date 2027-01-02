-- corrects: mo-61848
import Mathlib

/-!
Solutions of σ(p^n) = σ(q^m), https://mathoverflow.net/questions/61848
Credit: @pankajarm
Partial answer: restrictions on the solutions of σ(p^n) = σ(q^m) for all odd primes p, q and all exponents n, m ≥ 1,
with no bound on p, q, n, m. `main` proves: n and m have the same parity; p = q exactly when n = m; and a solution with
p < q has m ≥ 2, n ≥ m + 2, and n ≥ 8 if m = 2. The last line of `main` is the equality σ(2^4) = σ(5^2) = 31, which shows
that oddness of the primes is needed. Whether a solution with p ≠ q exists (a case of Goormaghtigh's conjecture, named
in the comments) stays open here.
-/

namespace OMA.S_mo_61848_c2

open scoped ArithmeticFunction.sigma

theorem main :
    (∀ p q n m : ℕ, p.Prime → q.Prime → p ≠ 2 → q ≠ 2 → 1 ≤ n → 1 ≤ m →
      σ 1 (p ^ n) = σ 1 (q ^ m) →
        n % 2 = m % 2 ∧ (p = q ↔ n = m) ∧
        (p < q → 2 ≤ m ∧ m + 2 ≤ n ∧ (m = 2 → 8 ≤ n))) ∧
    σ 1 (2 ^ 4) = 31 ∧ σ 1 (5 ^ 2) = 31 := by sorry

end OMA.S_mo_61848_c2
