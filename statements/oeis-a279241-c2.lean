-- corrects: oeis-a279241
import Mathlib

/-!
OEIS A279241 (https://oeis.org/A279241)
二次式的绝对值在整数区间 [-20, 19] 上连续取素数，两端均无法延长。
-/

namespace OMA.S_oeis_a279241_c2

def f (n : ℤ) : ℤ := 4 * n^2 + 2 * n + 41

theorem main :
    (∀ n m : ℤ, 2 * n = m → f n = m^2 + m + 41) ∧
    (∀ n : ℤ, -20 ≤ n → n ≤ 19 → Nat.Prime (f n).natAbs) ∧
    (¬ Nat.Prime (f (-21)).natAbs) ∧
    (¬ Nat.Prime (f 20).natAbs) := by sorry

end OMA.S_oeis_a279241_c2
