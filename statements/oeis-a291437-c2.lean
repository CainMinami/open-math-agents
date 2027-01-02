-- corrects: oeis-a291437
import Mathlib

/-!
# The smallest even k for which k * 3^m + 1 is never prime (OEIS A291437)

Source: OEIS A291437, name: "Smallest m >= 0 such that (2*n)*3^m + 1 is prime, or -1 if no such
value exists." Comments: "There exist even integers 2*n such that (2*n)*3^m + 1 is always composite.
It is conjectured that the smallest one is 125050976086 = A123159(3), therefore a(62525488043) =
-1."

**What was wrong.** The earlier file allowed k = 0. The entry starts at n = 1, so 2n is positive.
For k = 0 the number k * 3^m + 1 is 1, which is never prime, so 0 was the least element and the
statement was false for this reason alone.

**What changed.** The condition 0 < k is added.

Notes.
* "Always composite" is stated as "never prime". For k > 0 the number k * 3^m + 1 is at least 2, so
  the two are the same.
* The powers start at m = 0, as in the entry.
* The statement has two parts: no number 125050976086 * 3^m + 1 is prime, and every smaller positive
  even k gives a prime for some m. The second part is the hard one: it needs a prime for every such
  k.
-/

namespace OMA.S_oeis_a291437_c2

/-- No number `k * 3^m + 1` with `m ≥ 0` is prime. -/
def NeverPrime (k : ℕ) : Prop := ∀ m : ℕ, ¬ (k * 3 ^ m + 1).Prime

/-- **Conjecture (A291437).** The smallest positive even `k` such that `k * 3^m + 1` is never
prime is `125050976086`. -/
theorem main : IsLeast {k : ℕ | 0 < k ∧ Even k ∧ NeverPrime k} 125050976086 := by
  sorry

end OMA.S_oeis_a291437_c2
