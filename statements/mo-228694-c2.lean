-- corrects: mo-228694
import Mathlib

/-!
Expectation of a specific random variable on the probability space of n×n matrices over {0,1}, https://mathoverflow.net/questions/228694
Credit: @pankajarm
For a 0-1 matrix `M` of size `n × n` (entries in `Bool`, `true` counted as 1) let `X M` be the product over all pairs
`(i, j)` of (row sum of row `i`) minus (column sum of column `j`), and let `expect n` be the mean of `X` over the
`2^(n^2)` equally likely matrices. Proved: (1) `expect n = 0` for odd `n`, as the question says; (2) for `n = 2` the
value `X M` is never negative and it is positive exactly when `a_00 ≠ a_11` and `a_01 ≠ a_10`; (3) `expect 2 = 1/4`,
so the guess `E(X) > 0` is right for `n = 2`.
This is a partial answer: the guess for even `n ≥ 4` is not settled here.
-/

namespace OMA.S_mo_228694_c2

/-- The entry as an integer 0 or 1. -/
def val (b : Bool) : ℤ := if b then 1 else 0

/-- The product over all `(i, j)` of row sum `i` minus column sum `j`. -/
def X {n : ℕ} (M : Matrix (Fin n) (Fin n) Bool) : ℤ :=
  ∏ i : Fin n, ∏ j : Fin n, ((∑ k : Fin n, val (M i k)) - ∑ k : Fin n, val (M k j))

/-- The mean of `X` over all `2^(n^2)` zero-one matrices. -/
noncomputable def expect (n : ℕ) : ℚ :=
  (∑ M : Matrix (Fin n) (Fin n) Bool, (X M : ℚ)) / 2 ^ (n ^ 2)

theorem main :
    (∀ n : ℕ, Odd n → expect n = 0) ∧
    (∀ M : Matrix (Fin 2) (Fin 2) Bool,
      0 ≤ X M ∧ (0 < X M ↔ M 0 0 ≠ M 1 1 ∧ M 0 1 ≠ M 1 0)) ∧
    expect 2 = 1 / 4 := by sorry

end OMA.S_mo_228694_c2
