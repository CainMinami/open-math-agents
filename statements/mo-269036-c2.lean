-- corrects: mo-269036
import Mathlib

/-!
MathOverflow 269036, https://mathoverflow.net/questions/269036

行和缺失的质量即一步灭绝概率。极限是单位区间内最大的次调和函数。
若某处有正生存概率，则每个尾部的生存概率上确界均为一。
正矩阵在有界序列上的算子范数等于行和上确界，末项给出谱半径的 Gelfand 公式在此情形的值。
-/
namespace OMA.S_mo_269036_c2
open Filter Topology

noncomputable def step (P : ℕ → ℕ → ℝ) (f : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑' j, P i j * f j

noncomputable def survive (P : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun _ => 1
  | n+1 => step P (survive P n)

theorem main : ∀ P : ℕ → ℕ → ℝ, (∀ i j, 0 ≤ P i j) →
    (∀ i j, j ≤ i → P i j = 0) →
    (∀ i, Summable (P i) ∧ ∑' j, P i j ≤ 1) →
    ∃ h : ℕ → ℝ, (∀ i, Tendsto (fun n => survive P n i) atTop (𝓝 (h i))) ∧
      (∀ i, h i ∈ Set.Icc (0 : ℝ) 1) ∧ step P h = h ∧
      (∀ f : ℕ → ℝ, (∀ i, f i ∈ Set.Icc (0 : ℝ) 1) → f ≤ step P f → f ≤ h) ∧
      ((∃ i, 0 < h i) →
        (∀ k : ℕ, ∀ c : ℝ, c < 1 → ∃ j ≥ k, c < h j) ∧
        (∀ n, (⨆ i, survive P n i) = 1) ∧
        Tendsto (fun n => (⨆ i, survive P n i) ^ ((n : ℝ)⁻¹)) atTop (𝓝 1)) := by sorry

end OMA.S_mo_269036_c2
