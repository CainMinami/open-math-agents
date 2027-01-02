-- corrects: mse-1971626
import Mathlib

/-!
What is the state of Carmichael's totient function conjecture?, https://math.stackexchange.com/questions/1971626
Credit: @pankajarm
Partial answer: any counterexample to Carmichael's conjecture (a positive `n` that is the only
`m` with `φ m = φ n`) is divisible by 36, i.e. by both 4 and 9. The argument is Carmichael's
classical one: otherwise one of `2n`, `n/2`, `3n/2` or `2n/3` has the same totient.
Whether a counterexample exists at all is not covered; this only restricts its shape.
-/

namespace OMA.S_mse_1971626_c2

theorem main : ∀ n : ℕ, 0 < n →
    (∀ m : ℕ, m.totient = n.totient → m = n) → 36 ∣ n := by sorry

end OMA.S_mse_1971626_c2
