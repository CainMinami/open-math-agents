-- corrects: oeis-a045650
import Mathlib

/-!
# OEIS A045650: numbers not of the form k + ⌊log k⌋

Source: https://oeis.org/A045650
`a n` lists the numbers that cannot be expressed as `k + ⌊log k⌋` with `k` a (positive)
integer (3, 9, 23, 58, …). Conjecture: `lim a(n) = e^n`, read as `a(n) ~ e^n`.

Conventions. `k ≥ 1` and `log` is the natural logarithm; offset `1`.

What was corrected (issue #348062): the original edition (by Dugongue) let `P` hold at `m = 0`,
which is not of the form `k + ⌊log k⌋` with `k ≥ 1`, so `Nat.nth P` started at 0 rather than at the
entry's first term 3 and `a n` was the entry's term `a (n - 1)`; the merged disproof uses that shift.
The entry lists positive integers (complement of A212445; data 3, 9, 23, 58, ...). This edition adds
`1 ≤ m` to `P`; the offset, the definition of `a` and the conjecture `a(n) ~ e^n` are unchanged.
-/

namespace OMA.S_oeis_a045650_c2

open Filter Asymptotics Real

/-- `m` is a positive integer not of the form `k + ⌊log k⌋`. -/
def P (m : ℕ) : Prop := 1 ≤ m ∧ ¬ ∃ k : ℕ, 1 ≤ k ∧ (m : ℤ) = k + ⌊log k⌋

/-- A045650, indexed from `1`. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth P (n - 1)

theorem main : (fun n : ℕ => (a n : ℝ)) ~[atTop] fun n => exp n := by
  sorry

end OMA.S_oeis_a045650_c2
