-- corrects: mo-404537
import Mathlib

/-!
Automorphism groups of simple groups of Lie type, https://mathoverflow.net/questions/404537
Credit: @pankajarm
Background result: the counting facts behind LSpice's comments and answer, which read Steinberg's (a, b) as gcd.
For a finite field `F` with `q` elements, `x ^ f = 1` has `gcd(f, q - 1)` solutions in `Fˣ`; if `F` has
`q²` elements, the solutions of `x ^ (q+1) = 1 ∧ x ^ f = 1` number `gcd(f, q + 1)`; and, for all integers `q ≥ 1`
and `n ≥ 1`, the type D identities `gcd(2,q-1)² = gcd(4,q^n-1)` (n even), `gcd(4,q-1) = gcd(4,q^n-1)` and
`gcd(4,q+1) = gcd(4,q^n+1)` (n odd), `gcd(2,q²-1) = gcd(4,q^n+1)` (n even). Groups of Lie type themselves, the
identification of `Ĝ/G` with these homomorphism sets, and Suzuki/Ree automorphisms (Richard Lyons' answer) are
not covered.
-/

namespace OMA.S_mo_404537_c2

theorem main :
    (∀ (F : Type) [Field F] [Fintype F] (f : ℕ),
      Nat.card {x : Fˣ // x ^ f = 1} = f.gcd (Fintype.card F - 1)) ∧
    (∀ (F : Type) [Field F] [Fintype F] (f q : ℕ), Fintype.card F = q ^ 2 →
      Nat.card {x : Fˣ // x ^ (q + 1) = 1 ∧ x ^ f = 1} = f.gcd (q + 1)) ∧
    (∀ q n : ℕ, 1 ≤ q → Even n → 0 < n → (Nat.gcd 2 (q - 1)) ^ 2 = Nat.gcd 4 (q ^ n - 1)) ∧
    (∀ q n : ℕ, 1 ≤ q → Odd n → Nat.gcd 4 (q - 1) = Nat.gcd 4 (q ^ n - 1)) ∧
    (∀ q n : ℕ, 1 ≤ q → Odd n → Nat.gcd 4 (q + 1) = Nat.gcd 4 (q ^ n + 1)) ∧
    (∀ q n : ℕ, 1 ≤ q → Even n → 0 < n → Nat.gcd 2 (q ^ 2 - 1) = Nat.gcd 4 (q ^ n + 1)) := by
  sorry

end OMA.S_mo_404537_c2
