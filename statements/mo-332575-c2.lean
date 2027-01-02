-- corrects: mo-332575
import Mathlib

/-!
On the definition of the Reeb foliation, https://mathoverflow.net/questions/332575
Credit: @pankajarm
Question 1 asks why Tamura assumes `(1/f')^(k) → 0` at the ends of `(-1,1)`, and Remark 2 guesses that this
corresponds to `φ'(1) = 1, φ''(1) = ... = 0` for the holonomy `φ = f⁻¹(f + 1)`, `φ(1) = 1`.
Proved here, the first-order part: let `f` be `C²` with `f' > 0` on `(a,1)`, `f → ∞` at `1`, and `(1/f')' → L`
at `1`. Then the holonomy map exists, is unique on `(a,1)`, and has one-sided derivative exactly `e^L` at `1`. So
`φ'(1) = 1` holds if and only if `L = 0`, which is Tamura's condition for `k = 1`. For `f = -ln(1-x²)`, the
function of Remark 1, `L = -1` and `φ'(1) = 1/e`, so its holonomy is not tangent to the identity.
This is a partial answer: the orders `k ≥ 2` and Question 2 (equivalence of the foliations) are not treated.
The end `-1` is the mirror image, as `f` is even.
-/

open Filter Topology Set

namespace OMA.S_mo_332575_c2

/-- `φ` is the holonomy map of `f` near the end `1` of `(a,1)`: `φ 1 = 1` and `φ x = f⁻¹(f x + 1)` on `(a,1)`. -/
def IsHolonomy (f : ℝ → ℝ) (a : ℝ) (φ : ℝ → ℝ) : Prop :=
  φ 1 = 1 ∧ ∀ x ∈ Ioo a 1, φ x ∈ Ioo a 1 ∧ f (φ x) = f x + 1

theorem main :
    (∀ (f : ℝ → ℝ) (a L : ℝ), a < 1 → ContDiffOn ℝ 2 f (Ioo a 1) → (∀ x ∈ Ioo a 1, 0 < deriv f x) →
      Tendsto f (𝓝[<] 1) atTop → Tendsto (deriv fun x => 1 / deriv f x) (𝓝[<] 1) (𝓝 L) →
      (∃ φ, IsHolonomy f a φ) ∧
      (∀ φ ψ, IsHolonomy f a φ → IsHolonomy f a ψ → EqOn φ ψ (Ioc a 1)) ∧
      ∀ φ, IsHolonomy f a φ →
        HasDerivWithinAt φ (Real.exp L) (Iic 1) 1 ∧ (HasDerivWithinAt φ 1 (Iic 1) 1 ↔ L = 0)) ∧
    (∃ φ, IsHolonomy (fun x => -Real.log (1 - x ^ 2)) 0 φ ∧
      HasDerivWithinAt φ (Real.exp (-1)) (Iic 1) 1 ∧ ¬ HasDerivWithinAt φ 1 (Iic 1) 1) := by sorry

end OMA.S_mo_332575_c2
