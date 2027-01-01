-- corrects: mo-462557
import Mathlib

/-!
MathOverflow 462557, Marco Ripà 的最少线段覆盖猜想
https://mathoverflow.net/questions/462557

这里陈述原帖末尾的三种全局公式。每个分支都要求给出的段数能达到且最优，
并由四阶三维网格的最优值区分。参数范围与 Pessolano 和 Ripà
(arXiv:2611.28108, §4.4) 一致。按该文定义 1.1，折线允许重复顶点及孤立交点，
但不能重复描画正长度的子线段。顶点不限于格点或网格所在的盒子，无须闭合。
-/

namespace OMA.S_mo_462557_c2

abbrev Point (k : ℕ) := Fin k → ℝ

def gridPoint {n k : ℕ} (x : Fin k → Fin n) : Point k :=
  fun j => (x j).val

def onLink {k : ℕ} (a b p : Point k) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∀ j, p j = a j + t * (b j - a j)

/-- 只使用 v 0 至 v r 这 r+1 个顶点。 -/
def coverable (n k r : ℕ) : Prop :=
  0 < r ∧ ∃ v : ℕ → Point k,
    (∀ i < r, v i ≠ v (i + 1)) ∧
    (∀ i < r, ∀ j < r, i ≠ j →
      ∀ p q, onLink (v i) (v (i+1)) p → onLink (v j) (v (j+1)) p →
        onLink (v i) (v (i+1)) q → onLink (v j) (v (j+1)) q → p = q) ∧
    ∀ x : Fin k → Fin n, ∃ i < r, onLink (v i) (v (i+1)) (gridPoint x)

def optimum (n k r : ℕ) : Prop :=
  IsLeast {m : ℕ | coverable n k m} r

def formula (c : ℕ → ℕ) : Prop :=
  ∀ n k : ℕ, 3 ≤ n → 2 ≤ k →
    optimum n k ((n^k - 1) / (n - 1) + c k * (n - 3))

theorem main :
    (optimum 4 3 23 ∧ formula (fun k => k - 1)) ∨
    (optimum 4 3 22 ∧ formula (fun _ => 1)) ∨
    (optimum 4 3 21 ∧ formula (fun _ => 0)) := by sorry

end OMA.S_mo_462557_c2
