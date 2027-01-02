-- corrects: mo-401175
import Mathlib

/-!
MathOverflow 401175 asks for a possible analogue, in particular a sequence
space motivating a p-adic Hilbert space. We give a construction over every
complete ultrametric extension, including the proposed field L. Use the
identity involution, a norming symmetric bilinear form in place of positivity,
and the nonunital commutative algebra of null diagonal operators.
The C* identity below concerns this algebra, not all bounded operators.
-/

namespace OMA.S_mo_401175_c2

open scoped ZeroAtInfty

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [NontriviallyNormedField K]
      [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] [CompleteSpace K],
    let H := C₀(ℕ, K)
    CompleteSpace H ∧
    ∃ (e : ℕ → H) (B : H →ₗ[K] H →ₗ[K] K) (D : H →L[K] H →L[K] H),
      (∀ n m, e n m = if m = n then 1 else 0) ∧
      (∀ x : H, HasSum (fun n => x n • e n) x) ∧
      (∀ x y : H, HasSum (fun n => x n * y n) (B x y)) ∧
      (∀ x y, B x y = B y x) ∧
      (∀ x y, ‖B x y‖ ≤ ‖x‖ * ‖y‖) ∧
      (∀ x : H, ∀ c : ℝ, ‖x‖ ≤ c ↔ ∀ y : H, ‖y‖ ≤ 1 → ‖B x y‖ ≤ c) ∧
      (∀ x, (∀ y, B x y = 0) → x = 0) ∧
      (∀ a x : H, D a x = a * x) ∧
      (∀ a b, D (a * b) = (D a).comp (D b)) ∧
      (∀ a x y, B (D a x) y = B x (D a y)) ∧
      (∀ a, ‖D a‖ = ‖a‖) ∧
      (∀ a, ‖(D a).comp (D a)‖ = ‖D a‖ ^ 2) := by
  sorry

end OMA.S_mo_401175_c2
