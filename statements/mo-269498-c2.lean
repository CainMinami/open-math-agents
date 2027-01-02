-- corrects: mo-269498
import Mathlib

/-!
MathOverflow 269498 asks for other lower bounds on matrix orders.
For every integral matrix of infinite order we give a logarithmic bound,
expressed exponentially. We also give a linear bound when some nonzero
commutator with A commutes with A. For example, on a Jordan block of
size two one can take B to be the projection onto the first coordinate,
extended by zero on other blocks. Neither bound requires a determinant
condition or an exceptional set of moduli.

Bounds are stated for every positive return time, hence for the least
one, with infinite order automatically allowed when no return exists.
-/

namespace OMA.S_mo_269498_c2

def Returns {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (n k : ℕ) : Prop :=
  ∀ i j, (n : ℤ) ∣ (A ^ k - 1) i j

theorem main : ∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℤ),
    ((∀ k : ℕ, 0 < k → A ^ k ≠ 1) →
      ∃ b : ℕ, 1 < b ∧ ∀ n k : ℕ, 0 < n → 0 < k → Returns A n k → n ≤ b ^ k) ∧
    ((∃ B : Matrix (Fin d) (Fin d) ℤ,
      B * A - A * B ≠ 0 ∧ Commute (B * A - A * B) A) →
      ∃ c : ℕ, 0 < c ∧ ∀ n k : ℕ, 0 < n → 0 < k → Returns A n k → n ≤ c * k) := by sorry

end OMA.S_mo_269498_c2
