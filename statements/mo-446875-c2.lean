-- corrects: mo-446875
import Mathlib

/-! # Order and divisibility bounds for cyclic quotients of ZMod m × ZMod n

Source: https://mathoverflow.net/questions/446875
Credit: @yhay81

For any positive integers `m, n : ℕ` and any additive homomorphism
`f : ℤ →+ ZMod m × ZMod n`:
1. `Nat.card ((ZMod m × ZMod n) ⧸ f.range) * addOrderOf (f 1) = m * n`.
2. `addOrderOf (f 1) ∣ Nat.lcm m n`.
3. `Nat.gcd m n ∣ Nat.card ((ZMod m × ZMod n) ⧸ f.range)`.
4. These bounds are sharp: there exists `f : ℤ →+ ZMod m × ZMod n` with
   `addOrderOf (f 1) = Nat.lcm m n` and
   `Nat.card ((ZMod m × ZMod n) ⧸ f.range) = Nat.gcd m n`.

This corrected edition replaces the hardcoded `ZMod 9 × ZMod 27` (`243`, `27`)
specialization in `mo-446875` with the general theorem for all `0 < m`, `0 < n`
together with the `gcd` quotient-order divisibility and sharpness witness.

Not covered: classification of all finite abelian groups of rank at most 2 up to
isomorphism beyond cyclic quotients of `ZMod m × ZMod n`.
-/

namespace OMA.S_mo_446875_c2

theorem main :
    ∀ m n : ℕ, 0 < m → 0 < n →
      (∀ f : ℤ →+ ZMod m × ZMod n,
        Nat.card ((ZMod m × ZMod n) ⧸ f.range) * addOrderOf (f 1) = m * n ∧
        addOrderOf (f 1) ∣ Nat.lcm m n ∧
        Nat.gcd m n ∣ Nat.card ((ZMod m × ZMod n) ⧸ f.range)) ∧
      (∃ f : ℤ →+ ZMod m × ZMod n,
        addOrderOf (f 1) = Nat.lcm m n ∧
        Nat.card ((ZMod m × ZMod n) ⧸ f.range) = Nat.gcd m n) := by
  sorry

end OMA.S_mo_446875_c2
