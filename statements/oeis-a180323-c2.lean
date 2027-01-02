-- corrects: oeis-a180323
import Mathlib

/-!
OEIS A180323, https://oeis.org/A180323, necessity conjecture.
For squarefree positive l, a positive integer D has squarefree part l exactly
when l * D is a square. The conjecture imposes no search bound on k or m.
-/
namespace OMA.S_oeis_a180323_c2

def representable (l : ℕ) (x : ℝ) : Prop :=
  ∃ a b : ℤ, x = a + b * Real.sqrt l

theorem main :
    ∀ l : ℕ, 0 < l → Squarefree l →
    ∀ x y z : ℝ, representable l x → representable l y → representable l z →
    x ≠ 0 → y ≠ 0 → z ≠ 0 → x ^ 3 + y ^ 3 + z ^ 3 = 0 →
    ∃ k m : ℤ, 0 < k ∧ 0 < m ∧ 0 < k ^ 4 - 4 * k * m ^ 3 ∧
      IsSquare ((l : ℤ) * (k ^ 4 - 4 * k * m ^ 3)) := by sorry

end OMA.S_oeis_a180323_c2
