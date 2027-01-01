-- corrects: mo-263940
import Mathlib

namespace OMA.S_mo_263940_c2

/-!
For a line of absolute slope s, the fraction of horizontal crossings is
α = s/(1+s). Parametrizing by this fraction gives the mechanical word
below (phase β, lower convention at ties). The complete fractional tails
x satisfy x n = [0; d n, d (n+1), …]. Like quadratic irrationals these
numbers are badly approximable, although their digits never become periodic.
Source https://mathoverflow.net/questions/263940
-/

noncomputable def height (α β : ℝ) (n : ℕ) : ℤ := ⌊n * α + β⌋

noncomputable def digit (α β : ℝ) (A B n : ℕ) : ℕ :=
  if height α β (n+1) = height α β n then A else B

theorem main : ∀ (α β : ℝ) (A B : ℕ), 0 < α → α < 1 → Irrational α →
    0 < A → 0 < B → A ≠ B →
    (¬ ∃ N T : ℕ, 0 < T ∧ ∀ n ≥ N, digit α β A B (n+T) = digit α β A B n) ∧
    ∀ x : ℕ → ℝ, (∀ n, 0 < x n ∧ x n < 1) →
      (∀ n, x n * (digit α β A B n + x (n+1)) = 1) →
      ∀ (n : ℕ) (p : ℤ) (q : ℕ), 0 < q →
        1 ≤ ((A : ℝ) + B + 2) * (2 * q - 1 : ℝ) * |q * x n - p| := by sorry

end OMA.S_mo_263940_c2
