-- corrects: oeis-a097933-c2
import Mathlib

/-!
# OEIS A097933: Euler-type product and Heronian-triangle characterization

Source: https://oeis.org/A097933

Let `P` be the set of primes `p > 3` dividing `3 ^ ((p - 1) / 2) - 1`
(OEIS A097933: `11, 13, 23, 37, ...`).

The previous edition `oeis-a097933-c2` formalized only the first conjecture
(the Euler-type product identity `∏_{n ≥ 0} r (Nat.nth P n) = 2 / √3`, from
which `P`, `r`, and the product limit below are taken), and omitted the second
conjecture from the source: calling an integer `d > 1` admissible if there is
a primitive Heronian triangle (positive integer sides with gcd 1 and positive
integer area) with sides `b, b + d, b + 2d` for some integer `b`, the primes
dividing admissible `d` are precisely the terms of `P` (indeed, `d > 1` is
admissible if and only if every prime factor of `d` lies in `P`), and `b > d`
always holds.

`Nat.nth` uses zero-based indexing. We require `3 < p` explicitly because
natural-number division at `p = 2` gives `(2 - 1) / 2 = 0`, and `3` does not
divide `3 ^ 1 - 1`.
-/

namespace OMA.S_oeis_a097933_c3

open Filter Topology Real

/-- `p` is a prime greater than 3 dividing `3 ^ ((p - 1) / 2) - 1`. -/
def P (p : ℕ) : Prop := 3 < p ∧ p.Prime ∧ p ∣ 3 ^ ((p - 1) / 2) - 1

/-- The factor `r` attached to `p`. -/
noncomputable def r (p : ℕ) : ℝ :=
  if p % 4 = 1 then ((p : ℝ) - 1) / (p + 1) else ((p : ℝ) + 1) / (p - 1)

/-- `(x, y, z)` are the side lengths of a primitive Heronian triangle:
positive integers satisfying the strict triangle inequalities with
`gcd(x, y, z) = 1` and positive integer area `A` via Heron's formula. -/
def IsPrimitiveHeronian (x y z : ℕ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < z ∧
  x + y > z ∧ x + z > y ∧ y + z > x ∧
  Nat.gcd (Nat.gcd x y) z = 1 ∧
  ∃ A : ℕ, 0 < A ∧
    16 * (A : ℤ) ^ 2 =
      ((x : ℤ) + y + z) * (x + y - z) * (x + z - y) * (y + z - x)

/-- An integer `d > 1` is admissible if there exists `b : ℕ` such that
`(b, b + d, b + 2 * d)` is a primitive Heronian triangle. -/
def Admissible (d : ℕ) : Prop :=
  1 < d ∧ ∃ b : ℕ, IsPrimitiveHeronian b (b + d) (b + 2 * d)

theorem main :
    Tendsto (fun N : ℕ => ∏ i ∈ Finset.range N, r (Nat.nth P i)) atTop (𝓝 (2 / √3)) ∧
    (∀ p : ℕ, p.Prime → ((∃ d : ℕ, Admissible d ∧ p ∣ d) ↔ P p)) ∧
    (∀ d : ℕ, 1 < d → (Admissible d ↔ ∀ p : ℕ, p.Prime → p ∣ d → P p)) ∧
    (∀ d b : ℕ, IsPrimitiveHeronian b (b + d) (b + 2 * d) → d < b) := by
  sorry

end OMA.S_oeis_a097933_c3
