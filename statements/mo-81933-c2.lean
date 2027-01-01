-- corrects: mo-81933
import Mathlib

/-!
MathOverflow 81933. 按作者补充的范围取 α ≥ 1，在闭区间连续函数空间中
使用一致范数。U n 表示第 n+1 个空间。用实函数代表区间上的函数，
端点处取区间内导数。每阶的常数与维数和函数无关。
-/

namespace OMA.S_mo_81933_c2

abbrev J := Set.Icc (-1 : ℝ) 1
abbrev E := C(↥J, ℝ)

theorem main :
    ∀ α : ℝ, 1 ≤ α →
    ∃ (U : ℕ → Submodule ℝ E) (B : ℕ → ℝ),
      (∀ n, FiniteDimensional ℝ (U n) ∧ Module.finrank ℝ (U n) = n + 1) ∧
      (∀ n, U n ≤ U (n + 1)) ∧
      Dense (⋃ n, (U n : Set E)) ∧
      (∀ k, 0 < B k) ∧
      ∀ n, ∀ p ∈ U n, ∃ f : ℝ → ℝ,
        (∀ x : ↥J, f x = p x) ∧ ContDiffOn ℝ ⊤ f J ∧
        ∀ k : ℕ, ∀ x ∈ J, |iteratedDerivWithin k f J x| ≤
          B k * ((↑(n + 1) : ℝ) ^ (α * k)) * ‖p‖ := by sorry

end OMA.S_mo_81933_c2
