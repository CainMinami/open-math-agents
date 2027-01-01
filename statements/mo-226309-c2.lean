-- corrects: mo-226309
import Mathlib

/-!
# 倍增区间递推的归一化解

原题 https://mathoverflow.net/questions/226309 的第一组方程。
区间取左闭右开，故 j = 0 正好给出 α P₀ = P₁。归一化从 P₁ 开始。
以 r = α / (1 + α) 的二次幂迭代为底数，有限乘积给出每一项系数。
显式级数的相邻差除以第一阶尾和给出全部 Pⱼ。
-/

namespace OMA.S_mo_226309_c2

noncomputable section

def IsSolution (α : ℝ) (P : ℕ → ℝ) : Prop :=
  (∀ j, 0 ≤ P j) ∧ HasSum (fun i : ℕ => P (i + 1)) 1 ∧
    ∀ j, α * P j = ∑ i ∈ Finset.Ico (j + 1) (2 * j + 2), P i

def base (α : ℝ) (k : ℕ) : ℝ := (α / (1 + α)) ^ (2 ^ k : ℕ)

def coeff (α : ℝ) (k : ℕ) : ℝ :=
  ∏ i ∈ Finset.range k, base α (i + 1) / ((1 + α) * base α (i + 1) - α)

def series (α : ℝ) (j : ℕ) : ℝ := ∑' k, coeff α k * base α k ^ j

def closedForm (α : ℝ) (j : ℕ) : ℝ :=
  (series α j - series α (j + 1)) / series α 1

theorem main : ∀ α : ℝ, α < 1 →
    (0 < α → (∀ j : ℕ, Summable (fun k => coeff α k * base α k ^ j)) ∧
      0 < series α 1) ∧
    ∀ P : ℕ → ℝ, IsSolution α P ↔ 0 < α ∧ P = closedForm α := by sorry

end

end OMA.S_mo_226309_c2
