-- corrects: mo-203851
import Mathlib

/-!
MathOverflow 203851 asks why the quotient is periodic. Split the two zeta
factors between the original and reflected arguments using the functional
equation just once. The resulting product is invariant under reflection.
Even replacing the weighted zeta function by an arbitrary function leaves
the same quotient wherever division is defined. Translation by two reverses
both cosine signs, so their ratio survives unchanged.
-/

namespace OMA.S_mo_203851_c2

open Complex

noncomputable def Psi (s : ℂ) : ℂ :=
  (2 * (Real.pi : ℂ)) ^ (-s) * Gamma s * riemannZeta s ^ 2

noncomputable def weighted (s : ℂ) : ℂ :=
  (2 * (Real.pi : ℂ)) ^ (-s) * Gamma s * riemannZeta s

noncomputable def wave (s : ℂ) : ℂ := cos (Real.pi * s / 2)

noncomputable def productForm (a : ℂ → ℂ) (s : ℂ) : ℂ :=
  2 * a s * a (1 - s) * wave (1 - s)

def Regular (s : ℂ) : Prop :=
  (∀ n : ℕ, s ≠ -(n : ℂ)) ∧ (∀ n : ℕ, s ≠ (n : ℂ) + 1)

theorem main :
    (∀ s : ℂ, Regular s → Psi s = productForm weighted s) ∧
    (∀ (a : ℂ → ℂ) (s : ℂ), productForm a (1 - s) ≠ 0 →
      productForm a s / productForm a (1 - s) = wave (1 - s) / wave s) ∧
    (∀ s : ℂ, wave (s + 2) = -wave s) ∧
    Function.Periodic (fun s : ℂ => wave (1 - s) / wave s) 2 ∧
    (∀ s : ℂ, Regular s → Psi (1 - s) ≠ 0 →
      Psi s / Psi (1 - s) = tan (Real.pi * s / 2)) ∧
    (∀ s : ℂ, Regular s → Regular (s + 2) →
      Psi (1 - s) ≠ 0 → Psi (1 - (s + 2)) ≠ 0 →
      Psi (s + 2) / Psi (1 - (s + 2)) = Psi s / Psi (1 - s)) := by sorry

end OMA.S_mo_203851_c2
