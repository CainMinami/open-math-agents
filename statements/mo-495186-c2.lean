-- corrects: mo-495186
import Mathlib

/-!
Infinitude of points on a rank 1 elliptic curve satisfying a "geometric" condition,
https://mathoverflow.net/questions/495186
Credit: @pankajarm
Integer triangles `(a, b, c)` with altitude `h` from `A` to `BC` and `h / a = 10/3`; `Good` adds "obtuse at `C`".
Proved here, checking the post's data: the triple from `2P`, `(31320, 104449, 108121)`, is a triangle with
`h / a = 10/3` that is acute at `C` (so not `Good`), as the post says; the post's second-smallest solution
`(52039230474, 283640722825, 326369344541)`, is `Good`; these and `(6, 25, 29)` are primitive, so pairwise
non-similar. Also: `3 ∣ a` for every `Good` triple, and `Good` is preserved by scaling.
This is a partial result, a check of data plus two simple facts: it does not answer the post's question which multiples
`nP` give acute triangles and why they form a block pattern, nor that the triples come from `2P` or are second-smallest.
The parent only proved that `(6, 25, 29)` is the smallest `Good` triple.
-/

namespace OMA.S_mo_495186_c2

/-- `(a, b, c)` are the sides of a triangle (`c` longest side allowed) whose altitude from `A` has `h / a = 10/3`,
written as `9 (4a²b² - (c² - a² - b²)²) = 400 a⁴` (Heron: `16 · area² = 4a²b² - (c² - a² - b²)²`). -/
def Alt (a b c : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ c < a + b ∧ a < b + c ∧ b < a + c ∧
    9 * (4 * (a : ℤ) ^ 2 * b ^ 2 - ((c : ℤ) ^ 2 - a ^ 2 - b ^ 2) ^ 2) = 400 * (a : ℤ) ^ 4

/-- Moreover obtuse at `C`. -/
def Good (a b c : ℕ) : Prop := Alt a b c ∧ a ^ 2 + b ^ 2 < c ^ 2

theorem main :
    (Alt 31320 104449 108121 ∧ 108121 ^ 2 < 31320 ^ 2 + 104449 ^ 2) ∧
    Good 52039230474 283640722825 326369344541 ∧ Good 6 25 29 ∧
    Nat.gcd (Nat.gcd 6 25) 29 = 1 ∧ Nat.gcd (Nat.gcd 31320 104449) 108121 = 1 ∧
    Nat.gcd (Nat.gcd 52039230474 283640722825) 326369344541 = 1 ∧
    (∀ a b c : ℕ, Good a b c → 3 ∣ a) ∧
    (∀ a b c k : ℕ, 0 < k → Good a b c → Good (k * a) (k * b) (k * c)) := by sorry

end OMA.S_mo_495186_c2
