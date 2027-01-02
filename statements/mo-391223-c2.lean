-- corrects: mo-391223
import Mathlib

/-!
# Fixed-precision p-adic discrete logarithms and the valuation condition on g - 1

Source: https://mathoverflow.net/questions/391223
Credit: @jaredwilder, @yhay81

The parent statement quantified over all `g > 0`, allowing a trivial disproof at `g = 1`
(`1^0 = 1^1`). This corrected edition states the exact sharp valuation criterion for
recovering `n mod p^(D-1)` from `g^n mod p^D` for an odd prime `p` and `g >= 1` with
`p | (g - 1)`:

1. When `v_p(g - 1) = 1` (i.e., `p | (g - 1)` and `not (p^2 | (g - 1))`), for every
   `D >= 1` and all `m, n`, `g^m ≡ g^n [MOD p^D]` holds if and only if
   `m ≡ n [MOD p^(D - 1)]`, so `g^n mod p^D` uniquely determines `n mod p^(D - 1)`.
2. When `p^2 | (g - 1)` (even for `g > 1`, such as `p = 3, g = 10`), for every `D >= 3`,
   `g^(p^(D - 2)) ≡ g^0 [MOD p^D]` while `not (p^(D - 2) ≡ 0 [MOD p^(D - 1)])`, so no
   deterministic decoder can recover `n mod p^(D - 1)` from `g^n mod p^D`.

Not covered: the explicit truncated p-adic logarithm series formula and the case `p = 2`.
-/

namespace OMA.S_mo_391223_c2

theorem main :
    (∀ (p g D m n : ℕ), p.Prime → p ≠ 2 → 1 ≤ g → p ∣ g - 1 → ¬ p ^ 2 ∣ g - 1 → 1 ≤ D →
      (g ^ m ≡ g ^ n [MOD p ^ D] ↔ m ≡ n [MOD p ^ (D - 1)])) ∧
    (∀ (p g D : ℕ), p.Prime → 1 ≤ g → p ^ 2 ∣ g - 1 → 3 ≤ D →
      g ^ (p ^ (D - 2)) ≡ g ^ 0 [MOD p ^ D] ∧ ¬ (p ^ (D - 2) ≡ 0 [MOD p ^ (D - 1)])) := by
  sorry

end OMA.S_mo_391223_c2
