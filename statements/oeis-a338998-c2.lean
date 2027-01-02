-- corrects: oeis-a338998
import Mathlib

/-!
# Lehmer's totient problem, as quoted in OEIS A338998

Source: OEIS A338998, comment of Dec 26 2020: "composite 1-Lehmer numbers, that is, numbers n that
would satisfy the equation y * phi(n) = n-1, for some integer y > 1. Lehmer conjectured that no such
numbers exist." The original question is in D. H. Lehmer, On Euler's totient function, Bull. Amer.
Math. Soc. 38 (1932), 745-751.

**What was wrong.** The earlier statement ranged over all natural numbers n, and n = 0 refutes it:
in Lean φ(0) = 0 and 0 - 1 = 0, so y * φ(0) = 0 - 1 for every y.

**What changed.** n is now at least 2. Nothing else is different.

Notes.
* For n = 1 the equation reads y = 0, so this value does not matter.
* For n ≥ 2 the equation with y > 1 forces n to be composite, since φ(p) = p - 1 for a prime p. The
  word "composite" therefore needs no separate hypothesis.
* The entry OEIS A339909 quotes the same conjecture.
-/

namespace OMA.S_oeis_a338998_c2

/-- Lehmer's conjecture: `φ(n)` is never a proper divisor of `n - 1`. -/
theorem main : ∀ n y : ℕ, 2 ≤ n → 1 < y → y * Nat.totient n ≠ n - 1 := by
  sorry

end OMA.S_oeis_a338998_c2
