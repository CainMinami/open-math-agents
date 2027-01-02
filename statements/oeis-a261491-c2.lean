-- corrects: oeis-a261491
import Mathlib

/-!
# OEIS A261491 — 围住 n 个交叉点所需的最少棋子

https://oeis.org/A261491 及 N. Sieben (2008), Theorem 5.3。

无限方格棋盘按黑白两色分别使用对角坐标。黑格 Sum.inl (i,j) 代表普通坐标
(i+j,i-j)，白格 Sum.inr (i,j) 代表 (i+j+1,i-j)。这两张坐标表恰好无重复地
覆盖整个整数格。普通坐标 (x,y) 中 x+y 的奇偶性决定颜色，再由 x-y 求得对角坐标。
黑格的四个邻点在白格坐标中分别取 i 或 i-1、
j 或 j-1，白格到黑格则取加号。因此可分别用两个有限集记录区域，
按颜色对外部相邻空点去重，每个空点只需放一颗棋子。
-/

namespace OMA.S_oeis_a261491_c2

abbrev Coord := ℤ × ℤ
abbrev Cell := Coord ⊕ Coord
abbrev Region := Finset Coord × Finset Coord

def Inside (S : Region) : Cell → Prop
  | .inl x => x ∈ S.1
  | .inr x => x ∈ S.2

def Touch (a b : Coord) : Prop :=
  (a.1 = b.1 ∨ a.1 = b.1 + 1) ∧ (a.2 = b.2 ∨ a.2 = b.2 + 1)

def Adjacent : Cell → Cell → Prop
  | .inl a, .inr b => Touch a b
  | .inr b, .inl a => Touch a b
  | _, _ => False

/-- 从区域内某一点沿区域内的共边邻接步可以到达所有点。 -/
def IsPolyomino (S : Region) : Prop :=
  ∃ root, Inside S root ∧ ∀ x, Inside S x →
    Relation.ReflTransGen (fun a b => Inside S a ∧ Inside S b ∧ Adjacent a b) root x

def area (S : Region) : ℕ := S.1.card + S.2.card

/-- 另一颜色上所有相邻点的并集，黑格出发取 d = -1，白格出发取 d = 1。 -/
def neighbors (d : ℤ) (A : Finset Coord) : Finset Coord :=
  A.biUnion fun a => ({a.1, a.1 + d} : Finset ℤ) ×ˢ ({a.2, a.2 + d} : Finset ℤ)

def perimeter (S : Region) : ℕ :=
  (neighbors (-1) S.1 \ S.2).card + (neighbors 1 S.2 \ S.1).card

def IsMinimumPerimeter (n p : ℕ) : Prop :=
  (∃ S : Region, IsPolyomino S ∧ area S = n ∧ perimeter S = p) ∧
  ∀ T : Region, IsPolyomino T → area T = n → p ≤ perimeter T

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      IsMinimumPerimeter n (Nat.ceil (2 + Real.sqrt (8 * (n : ℝ) - 4))) := by sorry

end OMA.S_oeis_a261491_c2
