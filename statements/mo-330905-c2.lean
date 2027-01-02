-- corrects: mo-330905
import Mathlib

/-!
# 双圆周上的倒数分解公式与 Meir 积分的显式值

https://mathoverflow.net/questions/330905
原例及其代数分解来自 @saphitv 对 mo-330905 的证明。
一般公式只要求在圆周上验证两个函数恒等式。对有理函数可清分母验证，
无需逐个寻找重极点。它适用于具有所述分解的函数。
-/

namespace OMA.S_mo_330905_c2

noncomputable def integrand (a b x : ℂ) : ℂ :=
  ((a⁻¹ - 1) * (b⁻¹ - 1)) /
    ((1 - a*b*x) * (1 - a*b⁻¹*x) * (1 - a⁻¹*b*x) * (1 - a⁻¹*b⁻¹*x) *
      (1 - a*x)^2 * (1 - a⁻¹*x)^2 * (1 - b*x)^2 * (1 - b⁻¹*x)^2)

noncomputable def doubleIntegral (x : ℂ) : ℂ :=
  ∮ b in C(0, (99 / 100 : ℝ)), ∮ a in C(0, (99 / 100 : ℝ)), integrand a b x

noncomputable def twoPiI : ℂ := 2 * (Real.pi : ℂ) * Complex.I

noncomputable def numerator (z : ℂ) :=
  z^10 - z^8 - z^7 + 2*z^6 + 2*z^5 + 2*z^4 - z^3 - z^2 + 1

noncomputable def denominator (z : ℂ) :=
  (z-1)^6 * (z+1)^6 * (z^2+1)^2 * (z^2+z+1)^3

theorem main :
    (∀ (r s : ℝ), 0 < r → 0 < s →
      ∀ (F A B : ℂ → ℂ → ℂ) (U V : ℂ → ℂ),
      (∀ b : ℂ, ‖b‖ = s →
        (∀ z : ℂ, ‖z‖ ≤ r → DifferentiableAt ℂ (A b) z) ∧
        (∀ z : ℂ, ‖z‖ ≤ r⁻¹ → DifferentiableAt ℂ (B b) z) ∧
        (∀ a : ℂ, ‖a‖ = r → F a b = A b a - a⁻¹ * B b a⁻¹) ∧
        -B b 0 = U b - b⁻¹ * V b⁻¹) →
      (∀ z : ℂ, ‖z‖ ≤ s → DifferentiableAt ℂ U z) →
      (∀ z : ℂ, ‖z‖ ≤ s⁻¹ → DifferentiableAt ℂ V z) →
      (∮ b in C(0,s), ∮ a in C(0,r), F a b) = twoPiI^2 * (-V 0)) ∧
    (∀ x : ℂ, ‖x‖ < 1 / 10 →
      denominator x ≠ 0 ∧ doubleIntegral x = twoPiI^2 * numerator x / denominator x) := by
  sorry

end OMA.S_mo_330905_c2

