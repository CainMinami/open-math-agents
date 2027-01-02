-- corrects: oeis-a108628-c2
import Mathlib

/-!
# The crystal ball diagonal and congruences of A108628

Source: https://oeis.org/A108628

This edition adds the lattice-point count, identifies it with both published sums,
and replaces the finite prime checks in `oeis-a108628-c2` with all four conjectures.

The conjectures at offset zero, quoted from the source:

> Conjectures: a((p-1)/2) == 0 (mod p) and a((p^3-1)/2) == 0 (mod p^3) for primes p of the form 4*m + 1; a((p^3-1)/2) == 0 (mod p^2) for primes p of the form 4*m + 3; a((p^2-1)/2) == 0 (mod p^2) for primes p >= 5.
-/

namespace OMA.S_oeis_a108628_c3

/-- The integer coordinate model of the radius-`r` crystal ball in `A_d`.
The coordinate set has `d + 1` elements. A root step adds 1 to one coordinate
and subtracts 1 from another, so the distance from zero is the sum of the
positive coordinates. -/
def crystalBall (d r : ℕ) :=
  {x : Option (Fin d) → ℤ // (∑ i, x i) = 0 ∧ (∑ i, (x i).toNat) ≤ r}

/-- The lattice count on the secondary diagonal, with offset zero. -/
noncomputable def crystalCount (n : ℕ) : ℕ :=
  Nat.card (crystalBall (n + 1) n)

/-- The `n`-th term of OEIS A108628 (offset `0`), defined by the entry's primary formula
`a(n) = Sum_{k = 0..n+1} C(n+1, k)^2 * C(n+k, k-1)` with the `k = 0` term equal to `0`. -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 2),
    (Nat.choose (n + 1) k) ^ 2 * (if k = 0 then 0 else Nat.choose (n + k) (k - 1))

/-- The lattice count, both binomial formulas, and the four congruences. -/
theorem main :
    (∀ n : ℕ, crystalCount n = a n ∧
      a n = ∑ k ∈ Finset.range (n + 1),
        Nat.choose n k * Nat.choose (n + 1) k * Nat.choose (n + k + 1) k) ∧
    (∀ p : ℕ, p.Prime → p % 4 = 1 → p ∣ a ((p - 1) / 2)) ∧
    (∀ p : ℕ, p.Prime → p % 4 = 1 → p ^ 3 ∣ a ((p ^ 3 - 1) / 2)) ∧
    (∀ p : ℕ, p.Prime → p % 4 = 3 → p ^ 2 ∣ a ((p ^ 3 - 1) / 2)) ∧
    (∀ p : ℕ, p.Prime → 5 ≤ p → p ^ 2 ∣ a ((p ^ 2 - 1) / 2)) := by
  sorry

end OMA.S_oeis_a108628_c3
