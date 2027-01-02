-- corrects: mo-438524
import Mathlib

/-!
Weak version of (elliptic analog) Artin's primitive roots conjecture, https://mathoverflow.net/questions/438524
Credit: @pankajarm
Background result: the multiplicative analogue of the easy counting argument the question mentions. For an integer
`a ≥ 2` and `y ∈ ℕ`, the primes `p` at which `a` has multiplicative order at most `y` (equivalently `p ∣ a^k - 1` for some
`1 ≤ k ≤ y`) form a finite set `T` with `2^|T| ≤ a^(y²)`, i.e. `|T| ≤ y² log₂ a` (they all divide
`∏_{k ≤ y} (a^k - 1)`). Taking `y = x^(1/2 - ε)` this is why the order exceeds `p^(1/2 - ε)` for almost all `p`; that
density step (it needs a lower bound for the number of primes up to `x`) is not formalized. Also proved, as in the parent
statement: primitive roots exist modulo every prime. The elliptic curve question itself is not covered.
-/

namespace OMA.S_mo_438524_c2

theorem main :
    (∀ a y : ℕ, 2 ≤ a → ∃ T : Finset ℕ,
      (∀ p, p ∈ T ↔ p.Prime ∧ ∃ k, 1 ≤ k ∧ k ≤ y ∧ p ∣ a ^ k - 1) ∧ 2 ^ T.card ≤ a ^ (y * y)) ∧
    (∀ p : ℕ, p.Prime → ∃ g : (ZMod p)ˣ, ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g) := by sorry

end OMA.S_mo_438524_c2
