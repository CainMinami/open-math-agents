-- corrects: mo-344573
import Mathlib

/-!
MathOverflow 344573. Evaluate the symmetric sum for arbitrary real affine phases,
including distinct angles and all resonant signed frequencies. Each sign choice
contributes a closed geometric quotient or its value at resonance.
-/
namespace OMA.S_mo_344573_c2
open Complex

noncomputable def mode (x : ℝ) (s : Bool) : ℂ :=
  exp ((if s then (x : ℂ) else -(x : ℂ)) * I)

noncomputable def kernel (n : ℕ) (q : ℂ) : ℂ :=
  if q = 1 then 2 * (n : ℂ) + 1 else
    q ^ (-(n : ℤ)) * (q ^ (2 * n + 1) - 1) / (q - 1)

theorem main : ∀ (N n : ℕ) (_ : 0 < N) (b c : Fin N → ℝ),
    ((∑ p ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      ∏ j, Real.sin ((p : ℝ) * b j + c j)) : ℝ) =
    ∑ σ : Fin N → Bool,
      (∏ j, (if σ j then (1 : ℂ) else -1) * mode (c j) (σ j) / (2 * I)) *
        kernel n (∏ j, mode (b j) (σ j)) := by sorry

end OMA.S_mo_344573_c2
