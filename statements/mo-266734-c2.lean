-- corrects: mo-266734
import Mathlib

/-!
MathOverflow 266734. Constant-coefficient differential operators on nonempty
open sets are represented by their complex polynomial symbols. The open sets
specify the spatial domains. Strength is measured on the entire frequency
space, independently of the spatial domain. For nonzero symbols the two
ratio bounds are equivalently expressed using a common comparison constant.
-/

namespace OMA.S_mo_266734_c2

open MvPolynomial

/-- The iterated partial derivative `∂^α = ∏ᵢ ∂ᵢ^{αᵢ}` acting on polynomials in `m` variables. -/
noncomputable def dAlpha {m : ℕ} (α : Fin m → ℕ) : Module.End ℂ (MvPolynomial (Fin m) ℂ) :=
  ((List.finRange m).map (fun i => (pderiv i).toLinearMap ^ (α i))).prod

/-- Hörmander's `P̃(ξ) = (∑_α |∂^α P(ξ)|²)^{1/2}`, the sum over all multi-indices `α`. -/
noncomputable def tilde {m : ℕ} (P : MvPolynomial (Fin m) ℂ) (ξ : Fin m → ℝ) : ℝ :=
  Real.sqrt (∑' α : Fin m → ℕ, ‖eval (fun i => (ξ i : ℂ)) (dAlpha α P)‖ ^ 2)

/-- Equal strength: `P̃ / P̃'` and `P̃' / P̃` are bounded on `ℝ^m`. -/
def EqualStrength {m : ℕ} (P P' : MvPolynomial (Fin m) ℂ) : Prop :=
  ∃ C : ℝ, ∀ ξ : Fin m → ℝ, tilde P ξ ≤ C * tilde P' ξ ∧ tilde P' ξ ≤ C * tilde P ξ

/-- The symbol of `P ⊗ id + id ⊗ Q` on `ℝ^m × ℝ^n = ℝ^(m+n)`. -/
noncomputable def tensorSum {m n : ℕ} (P : MvPolynomial (Fin m) ℂ) (Q : MvPolynomial (Fin n) ℂ) :
    MvPolynomial (Fin (m + n)) ℂ :=
  rename (Fin.castAdd n) P + rename (Fin.natAdd m) Q

/-- Equal strength of the summands does not in general persist on the product domain. -/
theorem main : ¬ ∀ (m n : ℕ), 0 < m → 0 < n →
    ∀ (U : Set (Fin m → ℝ)) (V : Set (Fin n → ℝ)),
    IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
    ∀ (P P' : MvPolynomial (Fin m) ℂ) (Q Q' : MvPolynomial (Fin n) ℂ),
    P ≠ 0 → P' ≠ 0 → Q ≠ 0 → Q' ≠ 0 →
    tensorSum P Q ≠ 0 → tensorSum P' Q' ≠ 0 →
    EqualStrength P P' → EqualStrength Q Q' →
      EqualStrength (tensorSum P Q) (tensorSum P' Q') := by
  sorry

end OMA.S_mo_266734_c2
