-- corrects: mo-160791
import Mathlib

/-!
# 固定角格取值的标准 Young 表枚举

依据 MathOverflow 160791 中 Roland Bacher 的子图分解。按标号从小到大
列出格子，乘积序的线性扩张即为标准表。对斜形也采用同一约定。
前 k 个格子形成包含角格 c 的子图 μ。将余下两块斜形的交错排列
合并计入整个斜形 λ ∖ μ 的标准表数。
-/

namespace OMA.S_mo_160791_c2

abbrev Cell := ℕ × ℕ

noncomputable def tableaux (s : Finset Cell) : Finset (List Cell) :=
  s.toList.permutations.toFinset.filter (List.Pairwise fun x y : Cell ↦ ¬ y ≤ x)

def cuts (s : Finset Cell) (c : Cell) (k : ℕ) : Finset (Finset Cell) :=
  (s.powersetCard k).filter fun μ ↦
    c ∈ μ ∧ ∀ y ∈ μ, ∀ x ∈ s, x ≤ y → x ∈ μ

theorem main : ∀ (shape : YoungDiagram) (c : Cell), c ∈ shape.cells →
    (∀ x ∈ shape.cells, c ≤ x → x = c) →
    ∀ k : ℕ, 0 < k → k ≤ shape.cells.card →
    ((tableaux shape.cells).filter fun t ↦ t[k - 1]? = some c).card =
      ∑ μ ∈ cuts shape.cells c k,
        (tableaux (μ.erase c)).card * (tableaux (shape.cells \ μ)).card := by
  sorry

end OMA.S_mo_160791_c2
