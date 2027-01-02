-- corrects: mo-415983
import Mathlib

/-!
# 含体对角线的超立方体截面的顶点数

原题 https://mathoverflow.net/questions/415983 允许给出上界。
用相似变换将指定对角线的两端归一化为零向量与全一向量。
仿射平面经过原点，故可表示为线性子空间。
固定 m 时，上界关于 n 的次数为 ⌊m/2⌋。
-/

namespace OMA.S_mo_415983_c2

theorem main : ∀ (n m : ℕ) (V : Submodule ℝ (Fin n → ℝ)),
    Module.finrank ℝ V = m → (1 : Fin n → ℝ) ∈ V →
    (Set.extremePoints ℝ (Set.Icc (0 : Fin n → ℝ) 1 ∩ (V : Set (Fin n → ℝ)))).encard ≤
      ((n.choose (m / 2) * (2 ^ (m / 2) * 2) : ℕ) : ℕ∞) := by
  sorry

end OMA.S_mo_415983_c2
