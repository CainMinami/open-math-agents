-- corrects: mo-297397
import Mathlib

/-!
Computing Mertens' function in time O(sqrt(x)) - in practice, https://mathoverflow.net/questions/297397
Credit: @pankajarm
The identity in reuns's comment, ∑_{n=1}^{N} M(⌊N/n⌋) = 1 for N ≥ 1, and the upper-bound half of its remark that
⌊N/n⌋ takes about 2√N values: for every N the values ⌊N/n⌋, 1 ≤ n ≤ N, number at most 2⌊√N⌋ (so the identity
involves at most that many values of M). Here M(x) = ∑_{k=1}^{x} μ(k) for natural x. Background result: the
Lagarias–Odlyzko method, its implementations and running times, which the question asks about, are not covered.
-/

namespace OMA.S_mo_297397_c2

/-- The Mertens function `M(x) = ∑_{k = 1}^{x} μ(k)`. -/
def M (x : ℕ) : ℤ := ∑ k ∈ Finset.Ioc 0 x, ArithmeticFunction.moebius k

theorem main :
    (∀ N : ℕ, 1 ≤ N → ∑ n ∈ Finset.Ioc 0 N, M (N / n) = 1) ∧
    (∀ N : ℕ, ((Finset.Icc 1 N).image (fun n => N / n)).card ≤ 2 * Nat.sqrt N) := by sorry

end OMA.S_mo_297397_c2
