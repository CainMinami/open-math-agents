-- corrects: mo-368110
import Mathlib

/-!
Lehmer's totient problem: structure of a counterexample, https://mathoverflow.net/questions/368110
Credit: @pankajarm
Background result (Lehmer, 1932, elementary part): a composite `n > 1` with `φ(n) ∣ n - 1`
must be odd, squarefree, and have at least two distinct prime factors.
This does not settle whether counterexamples, if any, are finitely or infinitely many.
-/

namespace OMA.S_mo_368110_c2

theorem main : ∀ n : ℕ, 1 < n → ¬ n.Prime → Nat.totient n ∣ n - 1 →
    Odd n ∧ Squarefree n ∧ 2 ≤ n.primeFactors.card := by sorry

end OMA.S_mo_368110_c2
