-- corrects: mo-452101
import Mathlib

/-!
MathOverflow 452101. We give a special-function closed form using the
basic hypergeometric function (DLMF 17.4.1). For real arguments of equal
absolute value the second denominator vanishes. For complex arguments
of equal modulus we also give the exact partial-sum transformation when
all denominators exist, without assuming convergence on the unit circle.
-/
namespace OMA.S_mo_452101_c2

noncomputable def poch (a q : ℂ) (n : ℕ) : ℂ :=
  ∏ k ∈ Finset.range n, (1 - a * q ^ k)

noncomputable def term (a b c q z : ℂ) (n : ℕ) : ℂ :=
  poch a q n * poch b q n / (poch c q n * poch q q n) * z ^ n

noncomputable def phi (a b c q z : ℂ) : ℂ := ∑' n, term a b c q z n

noncomputable def value (x y : ℂ) : ℂ :=
  let q := y / x
  phi q q (q ^ 2) q x⁻¹ / (x - y)

noncomputable def series (x y : ℂ) (n : ℕ) : ℂ := 1 / (x ^ (n+1) - y ^ (n+1))

theorem main : ∀ x y : ℂ, 1 < ‖x‖ → 1 < ‖y‖ → x ≠ y →
    (‖x‖ ≠ ‖y‖ →
      Summable (fun n => ‖series x y n‖) ∧
      HasSum (series x y) (if ‖y‖ < ‖x‖ then value x y else -value y x)) ∧
    (‖x‖ = ‖y‖ →
      ((x.im = 0 ∧ y.im = 0) → x^2 = y^2) ∧
      ((∀ n : ℕ, x^(n+1) ≠ y^(n+1)) →
        ∀ N : ℕ, let q := y / x
        ∑ n ∈ Finset.range N, series x y n =
          (∑ n ∈ Finset.range N, term q q (q^2) q x⁻¹ n) / (x-y))) := by sorry

end OMA.S_mo_452101_c2
