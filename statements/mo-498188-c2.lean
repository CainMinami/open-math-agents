-- corrects: mo-498188
import Mathlib

/-!
Nontrivial bound for a sum involving the Möbius function and fractional parts, https://mathoverflow.net/questions/498188
Credit: @pankajarm

Partial answer. Let N_k be the product of the first k primes, ψ(x) = x - ⌊x⌋ - 1/2 and f_k(α) = ∑_{n ∣ N_k} μ(n) ψ(αn). The question
asks whether the trivial bound |f_k| ≤ 2^(k-1) can be improved, and whether sup |f_k| = o(2^k). `main` answers the first part by
a constant factor: |f_k(α)| ≤ (194/77)·2^(k-5) for all k ≥ 5 and all real α, which is 97/1232 < 0.079 times 2^k instead of 1/2.
It also proves the recursion f_{k+1}(α) = f_k(α) - f_k(p α), p the (k+1)-st prime, behind this bound, and that the bound is the exact
maximum for k = 5, attained at α = 113/2310. Whether sup |f_k| = o(2^k) is left open.
-/

namespace OMA.S_mo_498188_c2

/-- The product of the first `k` primes. -/
noncomputable def N (k : ℕ) : ℕ := ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i

/-- `ψ(x) = x - ⌊x⌋ - 1/2`. -/
noncomputable def ψ (x : ℝ) : ℝ := x - ⌊x⌋ - 1 / 2

/-- `f_k(α) = ∑_{n ∣ N_k} μ(n) ψ(αn)`. -/
noncomputable def f (k : ℕ) (α : ℝ) : ℝ := ∑ n ∈ (N k).divisors, (ArithmeticFunction.moebius n : ℝ) * ψ (α * n)

theorem main :
    (∀ (k : ℕ) (α : ℝ), 5 ≤ k → |f k α| ≤ 194 / 77 * 2 ^ (k - 5)) ∧
    (∀ (k : ℕ) (α : ℝ), f (k + 1) α = f k α - f k (Nat.nth Nat.Prime k * α)) ∧
    f 5 (113 / 2310) = 194 / 77 := by sorry

end OMA.S_mo_498188_c2
