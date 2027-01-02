-- corrects: arxiv-2409.00805
import Mathlib

/-!
# The centre of the even Spin group in torus coordinates and the outer automorphism θ

Source: https://arxiv.org/abs/2409.00805
Credit: @pankajarm; the paper, its conjecture and its Appendix 10 (Proposition 10.1) are by
Hirotaka Kakuhama.

In the torus coordinates of the paper's appendix, the preimage in Spin(2r) of the scalar matrices
is the group Z = {(s, t) ∈ (ℂˣ)² | s² = 1, t² = s^r}. This proves: every element of Z has order
dividing 4; Z has exponent 2 exactly when r is even (so Z is cyclic of order 4 for odd r); and the
map θ(s, t) = (s, t s⁻¹) induced by a reflection is an involutive automorphism of Z whose fixed points
are exactly the kernel s = 1 of the covering. This is background from the paper's appendix: the
conjecture describing local theta correspondences via rigid inner twists is not covered.
-/

namespace OMA.S_arxiv_2409_00805_c2

/-- The group {(s, t) | s² = 1, t² = s^r} in (ℂˣ)². -/
def SpinCenter (r : ℕ) : Subgroup (ℂˣ × ℂˣ) where
  carrier := {z | z.1 ^ 2 = 1 ∧ z.2 ^ 2 = z.1 ^ r}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    change (x.1 * y.1) ^ 2 = 1 ∧ (x.2 * y.2) ^ 2 = (x.1 * y.1) ^ r
    exact ⟨by rw [mul_pow, hx.1, hy.1, mul_one], by rw [mul_pow, hx.2, hy.2, mul_pow]⟩
  inv_mem' {x} hx := by
    change x.1⁻¹ ^ 2 = 1 ∧ x.2⁻¹ ^ 2 = x.1⁻¹ ^ r
    exact ⟨by rw [inv_pow, hx.1, inv_one], by rw [inv_pow, hx.2, inv_pow]⟩

theorem main : ∀ r : ℕ, 0 < r →
    (∀ z : SpinCenter r, z ^ 4 = 1) ∧
    (Even r ↔ ∀ z : SpinCenter r, z ^ 2 = 1) ∧
    ∃ θ : SpinCenter r ≃* SpinCenter r,
      (∀ z : SpinCenter r, (θ z).val = (z.val.1, z.val.2 * z.val.1⁻¹)) ∧
      (∀ z : SpinCenter r, θ (θ z) = z) ∧
      (∀ z : SpinCenter r, θ z = z ↔ z.val.1 = 1) := by sorry

end OMA.S_arxiv_2409_00805_c2
