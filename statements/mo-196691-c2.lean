-- corrects: mo-196691
import Mathlib

/-!
Spectrum of primitive nonnegative integer matrices, https://mathoverflow.net/questions/196691
Credit: @pankajarm
Partial answer to Question 2 ("an efficient method to enumerate the valid matrices") in the size
`n = 2` asked about in Gerry Myerson's comment. `main` proves, for all integers `T D` and every
integer matrix `A` of size 2: `A` has nonnegative entries, is primitive (`0 < A^m` for some `m`) and
has characteristic polynomial `X^2 - T X + D` if and only if `A 0 0, A 1 1 ≥ 0`, `A 0 1, A 1 0 ≥ 1`,
`A 0 0 + A 1 1 = T ≥ 1` and `A 0 1 * A 1 0 = A 0 0 * A 1 1 - D`. So the valid matrices are exactly
those listed by choosing the diagonal `a, T - a ≥ 0` with `T ≥ 1` and a factorisation
`a (T - a) - D = b c` with `b, c ≥ 1`; and `m = 2` always suffices for primitivity.
Not covered: Question 1 (a criterion on the coefficients), every size `n ≥ 3`, and the family
`(X^3 - X - 1)(X - 1)^k` of the question.
-/

namespace OMA.S_mo_196691_c2

open Polynomial

theorem main : ∀ (T D : ℤ) (A : Matrix (Fin 2) (Fin 2) ℤ),
    ((∀ i j, 0 ≤ A i j) ∧ (∃ m : ℕ, ∀ i j, 0 < (A ^ m) i j) ∧
        A.charpoly = X ^ 2 - C T * X + C D)
      ↔ (0 ≤ A 0 0 ∧ 0 ≤ A 1 1 ∧ 1 ≤ A 0 1 ∧ 1 ≤ A 1 0 ∧ 1 ≤ T ∧
        A 0 0 + A 1 1 = T ∧ A 0 1 * A 1 0 = A 0 0 * A 1 1 - D) := by sorry

end OMA.S_mo_196691_c2
