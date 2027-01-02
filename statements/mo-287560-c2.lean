-- corrects: mo-287560
import Mathlib

/-!
Primality test similar to the AKS test, https://mathoverflow.net/questions/287560
Credit: @pankajarm
`P a n` is `P_n^{(a)}(x)`, defined by the question's recurrence in `ℤ[X]`. `main` proves the "only if"
half of the claim, in a stronger form: for every odd prime `p` and every integer `a` (no coprimality
needed), `P_p^{(a)}(x) ≡ x^p (mod p)` as polynomials; hence also modulo `(x^r - 1, p)` for every `r`,
so the modified step 5 never declares a prime composite.
This is a partial answer: the converse (composite `n` fail the test) and the correctness of the
modified AKS algorithm are not covered. Proof idea: `x + √(x²+a)` as a 2×2 matrix and Frobenius.
-/

namespace OMA.S_mo_287560_c2

open Polynomial

noncomputable def P (a : ℤ) : ℕ → ℤ[X]
  | 0 => 1
  | 1 => X
  | (n + 2) => 2 * X * P a (n + 1) + C a * P a n

theorem main : ∀ (a : ℤ) (p : ℕ), p.Prime → p ≠ 2 →
    (P a p).map (Int.castRingHom (ZMod p)) = X ^ p ∧
    ∀ r : ℕ, (X ^ r - 1 : (ZMod p)[X]) ∣ (P a p).map (Int.castRingHom (ZMod p)) - X ^ p := by
  sorry

end OMA.S_mo_287560_c2
