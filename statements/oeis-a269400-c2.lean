-- corrects: oeis-a269400
import Mathlib

/-!
# Sums of four squares with a square quartic form (OEIS A269400)

Source: OEIS A269400, name: "Number of ordered ways to write n as w^2 + x^2 + y^2 + z^2 with
6*w^2*x^2 + 12*x^2*y^2 + 52*y^2*z^2 + 27*z^2*w^2 a square, where w,x,y are nonnegative integers and
z is a positive integer." Comments, Conjecture (i): "a(n) > 0 for all n > 0, and a(n) = 1 only for n
= 3, 15, 31, 39, 71, 79, 195, 311, 319, 403, 559, 591, 683, 719, 1031, 1439, 1643, 2519, 6879, 2^k,
2^(2k+1)*39 (k = 0,1,2,...). Also, any positive integer can be written as w^2 + x^2 + y^2 + z^2 with
x a positive integer and w,y,z nonnegative integer such that 6*w^2*x^2 + 12*x^2*y^2 + 52*y^2*z^2 +
27*z^2*w^2 is a square."

**What was wrong.** The printed list has lost the number 231: a(231) = 1, and the only
representation is 231 = 5^2 + 11^2 + 2^2 + 9^2, with the value 309^2. The accepted disproof uses
only this slip. The second sentence of (i) was missing in the earlier file.

**What changed.** The number 231 is added to the list. This is a repair of the printed list. `main`
also states the second sentence of (i).

Notes.
* Conjecture (ii) of the entry, about fifteen other triples of coefficients, is a different claim
  and is not part of this statement.
* "Only for" is stated as: if a(n) = 1, then n is in the list.
* The set of quadruples is finite for every n.
* Checked by computer for n <= 40000: a(n) > 0, a(n) = 1 exactly for the numbers of the list with
  231 added, and the second sentence holds.
-/

namespace OMA.S_oeis_a269400_c2

/-- `n = w² + x² + y² + z²`, and the quartic form of the entry is a square. -/
def Rep (n w x y z : ℕ) : Prop :=
  w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = n ∧
    IsSquare (6 * w ^ 2 * x ^ 2 + 12 * x ^ 2 * y ^ 2 + 52 * y ^ 2 * z ^ 2 + 27 * z ^ 2 * w ^ 2)

/-- A269400: the number of these representations with `z > 0`. -/
noncomputable def a (n : ℕ) : ℕ :=
  {t : ℕ × ℕ × ℕ × ℕ | 0 < t.2.2.2 ∧ Rep n t.1 t.2.1 t.2.2.1 t.2.2.2}.ncard

/-- **Conjecture (A269400, part (i)), with 231 in the list.** -/
theorem main :
    (∀ n : ℕ, 0 < n → 0 < a n) ∧
    (∀ n : ℕ, a n = 1 →
      n ∈ ({3, 15, 31, 39, 71, 79, 195, 231, 311, 319, 403, 559, 591, 683, 719, 1031, 1439, 1643,
        2519, 6879} : Finset ℕ) ∨ (∃ k : ℕ, n = 2 ^ k) ∨ ∃ k : ℕ, n = 2 ^ (2 * k + 1) * 39) ∧
    ∀ n : ℕ, 0 < n → ∃ w x y z : ℕ, 0 < x ∧ Rep n w x y z := by
  sorry

end OMA.S_oeis_a269400_c2
