-- corrects: mo-44817
import Mathlib

/-!
# 矩形棋盘上的单词与两族平面递推

Peter Shor 的问题 https://mathoverflow.net/questions/44817 （CC BY-SA 4.0）。

在 (j+1) × (k+1) 棋盘上独立地记录 n 次落点，允许重复。
计数事件是最后一行和最后一列中至少有一条从未被访问。
两族递推分别联系相邻的行数、相邻的列数，公共方向是单词长度。
对第三族的排除甚至允许每个不同的平移量 (a,b) 各自附带一个长度增量。
这也包括法向量在长度方向分量非零的斜平面上的有限平移关系。
-/

namespace OMA.S_mo_44817_c2

open Finset

def words (n j k : ℕ) : Finset (Fin n → ℕ × ℕ) :=
  Fintype.piFinset (fun _ : Fin n => range j ×ˢ range k)

def missed (n j k : ℕ) : ℕ :=
  (words n (j+1) k ∪ words n j (k+1)).card

/-- 沿长度方向的算子 (E - y)(E - z)，其中 E 把长度增加一。 -/
noncomputable def diff₂ (A : ℕ → ℕ → ℕ → ℕ) (n j k : ℕ) (y z : ℝ) : ℝ :=
  A (n+2) j k - (y+z) * A (n+1) j k + y*z * A n j k

/-- 固定 k，使用两个相邻宽度和三个相邻长度的多项式系数递推。 -/
def WidthRecurrence (A : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n j k : ℕ,
    ((j : ℝ)+1) * diff₂ A n j k (j*(k+1 : ℝ)) (j*(k : ℝ)) +
    ((k : ℝ)-j) * diff₂ A n (j+1) k ((j+2 : ℝ)*k) ((j+1 : ℝ)*(k+1)) = 0

/-- 变量依次为 j、k、n，允许任意实系数。 -/
abbrev Coefficient := Polynomial (Polynomial (Polynomial ℝ))

noncomputable def specialize (p : Coefficient) (j k : ℕ) : Polynomial ℝ :=
  (p.eval (j : Polynomial (Polynomial ℝ))).eval (k : Polynomial ℝ)

/-- 有限非空支集只列出非零系数。取 h 恒为零即为固定长度的第三族。 -/
def TransverseRecurrence (A : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∃ s : Finset (ℕ × ℕ), ∃ c : ℕ × ℕ → Coefficient, ∃ h : ℕ × ℕ → ℕ,
    s.Nonempty ∧ (∀ u ∈ s, c u ≠ 0) ∧ ∀ n j k : ℕ,
      (∑ u ∈ s, (specialize (c u) j k).eval (n : ℝ) *
        (A (n+h u) (j+u.1) (k+u.2) : ℝ)) = 0

theorem main : WidthRecurrence missed ∧
    WidthRecurrence (fun n j k => missed n k j) ∧
    ¬ TransverseRecurrence missed := by
  sorry

end OMA.S_mo_44817_c2
