-- corrects: mo-239833
import Mathlib

/-!
Solving polynomial equations modulo 1, https://mathoverflow.net/questions/239833
Credit: @pankajarm
Background result, making precise note (b) of the question (due to the asker, H A Helfgott):
for the quadratic `P(x) = x²/q` with `q` a positive integer and `I = [c/q, (c+1)/q)` a target
interval of length `1/q` in `ℝ/ℤ`, the fractional part of `P(m)` is `(m² mod q)/q`, so the
solutions `m` of `P(m) ∈ I` are exactly the solutions of the congruence `m² ≡ c (mod q)`,
i.e. the square roots of `c` modulo `q`. This is a partial answer: the algorithmic question
for general `P` and general intervals is not covered.
-/

namespace OMA.S_mo_239833_c2

/-- The fractional part of `P(m)`, for `P` the polynomial `x ↦ x²/q`. -/
noncomputable def fracSquareOver (q : ℕ) (m : ℤ) : ℝ := Int.fract ((m : ℝ) ^ 2 / (q : ℝ))

theorem main : ∀ (q c : ℕ) (m : ℤ), 0 < q → c < q →
    fracSquareOver q m = ((m ^ 2 % (q : ℤ) : ℤ) : ℝ) / (q : ℝ) ∧
    (fracSquareOver q m ∈ Set.Ico ((c : ℝ) / (q : ℝ)) (((c : ℝ) + 1) / (q : ℝ)) ↔
      (m : ZMod q) ^ 2 = (c : ZMod q)) := by sorry

end OMA.S_mo_239833_c2
