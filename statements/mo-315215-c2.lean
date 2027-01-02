-- corrects: mo-315215
import Mathlib

/-!
MathOverflow 315215 asks to minimize the sum of two off-diagonal Frobenius
norms by simultaneous similarity. Does a global minimizer always exist?
V and W represent a change of basis and its two-sided inverse.
-/
namespace OMA.S_mo_315215_c2

noncomputable def offNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, if i = j then 0 else ‖M i j‖ ^ 2)

noncomputable def cost {n : ℕ} (A B V W : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  offNorm (V * A * W) + offNorm (V * B * W)

theorem main : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ),
    A * A.conjTranspose ≠ A.conjTranspose * A →
    B * B.conjTranspose ≠ B.conjTranspose * B →
    A.conjTranspose ≠ A → B.conjTranspose ≠ B → A * B ≠ B * A →
    ∃ V W : Matrix (Fin n) (Fin n) ℂ, V * W = 1 ∧ W * V = 1 ∧
      ∀ X Y : Matrix (Fin n) (Fin n) ℂ, X * Y = 1 → Y * X = 1 →
        cost A B V W ≤ cost A B X Y := by sorry

end OMA.S_mo_315215_c2
