-- corrects: mo-27083
import Mathlib

namespace OMA.S_mo_27083_c2

/-! 正二十面体的两个极点为 0 和 11，两个纬圈分别为 1 至 5 和 6 至 10。
表中每一行按环序列出一个顶点的邻点。截角后，原有向边 (u,v)
对应靠近 u 的新顶点，编号为 12*u+v。 -/
def rings : List (List ℕ) :=
  [[1, 2, 3, 4, 5],
   [0, 2, 6, 10, 5], [0, 3, 7, 6, 1], [0, 4, 8, 7, 2],
   [0, 5, 9, 8, 3], [0, 1, 10, 9, 4],
   [11, 10, 1, 2, 7], [11, 6, 2, 3, 8], [11, 7, 3, 4, 9],
   [11, 8, 4, 5, 10], [11, 9, 5, 1, 6],
   [10, 9, 8, 7, 6]]

def pentagons : List (List ℕ) :=
  rings.zipWith (fun vs u => vs.map (fun v => 12*u + v)) (List.range 12)

def vertices : List ℕ := pentagons.flatten

def shift (w : List ℕ) : List ℕ := w.drop 1 ++ w.take 1

/-- 以 144 为基数，先小后大编码无向边。所有合法顶点编号均小于 144。 -/
def tube (a b : ℕ) : ℕ := 144 * min a b + max a b

def passages (w : List ℕ) : List ℕ := w.zipWith tube (shift w)

/-- 五边形的 60 条边，加上原二十面体的 30 条边截去两端后留下的部分。 -/
def tubes : List ℕ :=
  pentagons.flatMap passages ++
    (vertices.filter (fun x => x / 12 < x % 12)).map
      (fun x => tube x (12 * (x % 12) + x / 12))

/-- 一根线首尾相接。每个顶点经过三次，每根管穿过两次。
循环序列中相隔两步的顶点不同，故每次都换管，包括接头处。
在三价顶点，这也保证三种无序管对各连接一次。 -/
theorem main : ∃ w : List ℕ,
    w.Perm (vertices ++ vertices ++ vertices) ∧
    (passages w).Perm (tubes ++ tubes) ∧
    (w.zipWith (fun a b => a != b) (shift (shift w))).all id = true := by
  sorry

end OMA.S_mo_27083_c2
