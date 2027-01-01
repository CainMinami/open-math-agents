-- corrects: mo-438749
import Mathlib

/-!
MathOverflow 438749. 按 DLMF 10.25.2、10.27.3、10.27.4 在正实轴上定义非整数阶 K。
倒数展开以 (x/2)^|ν| 为前因子，余下两变量分别是 (x/2)^2 和 (x/2)^(2|ν|)。
HasSum 对整个双指标族求和，因而不依赖求和顺序。
-/
namespace OMA.S_mo_438749_c2

noncomputable def coeff (s : ℝ) (n : ℕ) : ℝ :=
  ((n.factorial : ℝ) * Real.Gamma (n + s + 1))⁻¹

noncomputable def besselI (s x : ℝ) : ℝ :=
  (x / 2) ^ s * ∑' n : ℕ, coeff s n * ((x / 2) ^ 2) ^ n

noncomputable def besselK (ν x : ℝ) : ℝ :=
  Real.pi / (2 * Real.sin (|ν| * Real.pi)) * (besselI (-|ν|) x - besselI |ν| x)

theorem main :
    ∀ ν : ℝ, -(1 / 2) < ν → (∀ k : ℤ, ν ≠ (k : ℝ)) →
      ∃ (c : ℕ × ℕ → ℝ) (r : ℝ), 0 < r ∧
        ∀ x : ℝ, 0 < x → x < r →
          HasSum (fun p : ℕ × ℕ ↦
            (x / 2) ^ |ν| * c p * ((x / 2) ^ 2) ^ p.1 *
              ((x / 2) ^ (2 * |ν|)) ^ p.2) (besselK ν x)⁻¹ := by
  sorry

end OMA.S_mo_438749_c2
