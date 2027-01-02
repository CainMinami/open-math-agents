-- corrects: mo-43580
import Mathlib

/-!
Barban-Davenport-Halberstam without von Mangoldt weights, https://mathoverflow.net/questions/43580
Credit: @pankajarm
Background result for the first step of deriving the prime version from the Λ version: for all
N, q, a, the sum of Λ(n) over n ≤ N with n ≡ a (mod q) and the sum of log p over primes p ≤ N with
p ≡ a (mod q) differ by at least 0 and at most ⌊√N⌋ · ⌊log₂ N⌋ · log N, uniformly in q and a (only
prime powers p^k with k ≥ 2 contribute). The second step (partial summation from log p weights to
counting primes) and the reference asked for (Iwaniec–Kowalski, Theorem 17.5, per the answer) are
not covered.
-/

namespace OMA.S_mo_43580_c2

open ArithmeticFunction

theorem main : ∀ N q a : ℕ,
    0 ≤ (∑ n ∈ (Finset.Icc 1 N).filter (fun n => n ≡ a [MOD q]), vonMangoldt n) -
        ∑ p ∈ (Finset.Icc 1 N).filter (fun n => n.Prime ∧ n ≡ a [MOD q]), Real.log p ∧
    (∑ n ∈ (Finset.Icc 1 N).filter (fun n => n ≡ a [MOD q]), vonMangoldt n) -
        ∑ p ∈ (Finset.Icc 1 N).filter (fun n => n.Prime ∧ n ≡ a [MOD q]), Real.log p
      ≤ ((Nat.sqrt N * Nat.log 2 N : ℕ) : ℝ) * Real.log N := by
  sorry

end OMA.S_mo_43580_c2
