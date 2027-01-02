-- corrects: oeis-a265716
import Mathlib

/-!
# A265716: n IMPL 2n and McEachen's bitwise-or formula with recursive A003817

Source: https://oeis.org/A265716 and https://oeis.org/A003817
Credit: @ivillar, @yhay81

This corrected edition states Bill McEachen's conjecture (Dec 13 2021) from
OEIS A265716: `a(n)` = bitor(A003817(n) - n, 2*n) for all `n >= 0`, where
A265716(n) = n IMPL (2*n) (Reinhard Zumkeller's bitwise implication).
In oeis-a265716, A003817 was defined directly by its closed form
2 ^ Nat.size n - 1 rather than its OEIS definition A003817(0) = 0,
A003817(n) = A003817(n - 1) OR n. Here A003817 is defined directly by
this bitwise-OR recurrence.
Not covered: other formulas or properties of A265716 or A003817.
-/

namespace OMA.S_oeis_a265716_c2

/-- Bitwise implication `n IMPL k`, following the Mathematica program of A265716. -/
def impl (n k : ℕ) : ℕ := if n = 0 then 0 else (2 ^ Nat.size k - 1 - n) ||| k

/-- A265716: `a(n)` = n IMPL (2n). -/
def a (n : ℕ) : ℕ := impl n (2 * n)

/-- A003817 by its OEIS definition: A003817(0) = 0, A003817(n+1) = A003817(n) OR (n+1). -/
def A003817 : ℕ → ℕ
  | 0 => 0
  | n + 1 => A003817 n ||| (n + 1)

/-- McEachen's conjecture: `a(n)` = bitor(A003817(n) - n, 2n) for all `n ≥ 0`. -/
theorem main : ∀ n : ℕ, a n = (A003817 n - n) ||| (2 * n) := by
  sorry

end OMA.S_oeis_a265716_c2
