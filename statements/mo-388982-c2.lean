-- corrects: mo-388982
import Mathlib

/-!
Solution distribution in a quadratic congruence, https://mathoverflow.net/questions/388982
Credit: @pankajarm

This is a partial answer: a spacing fact for the roots. If `r² ≡ m² + 2 (mod M)` and `q ≥ 1` with
`q²(m² + 2) < M`, then `q r` is at distance at least `√M` from every multiple of `M`, i.e.
`M ≤ (q r - a M)²` for all integers `a`. With `q = 1` this gives `1/‖r/M‖ ≤ √M` for every root
when `m² + 2 < M` (so for all `m ≤ M^(1/100)` once `M` is large).
The reason is that `m² + 2` is never a perfect square. Not covered: the bound
`Σ(M) ≪ M^(2/100 - δ)` that the question asks for.
-/

namespace OMA.S_mo_388982_c2

theorem main : ∀ (M : ℕ) (m r q a : ℤ), 0 < q → r ^ 2 ≡ m ^ 2 + 2 [ZMOD M] →
    q ^ 2 * (m ^ 2 + 2) < M → (M : ℤ) ≤ (q * r - a * M) ^ 2 := by
  sorry

end OMA.S_mo_388982_c2
