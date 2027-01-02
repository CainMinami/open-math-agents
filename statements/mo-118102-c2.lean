-- corrects: mo-118102
import Mathlib

/-!
# 用闭路重组证明中心子群的指数次幂公式

原题 https://mathoverflow.net/questions/118102 要求避开 transfer，提问者也排除了
用陪集代表元重写它的做法。这里把直接证明所用的组合命题一并列为结论。

在顶点集 Q 上，从 q 出发、标号为 x 的边到达 q * π x。闭路的值是沿途标号
按顺序相乘。第一部分要求证明，同一多重边集的所有闭路分解具有相同的总值，
并给出从每个顶点各走一次同一个词所得到的总值。将词 [g,h] 的边按标号
重新分成两组闭路，就得到第二部分的幂映射公式。全程无需选取陪集代表元。
-/

namespace OMA.S_mo_118102_c2

variable {G Q : Type} [Group G] [Group Q]

def edges (π : G →* Q) : Q → List G → Multiset (Q × G)
  | _, [] => 0
  | q, x :: w => (q, x) ::ₘ edges π (q * π x) w

/-- 一族闭路恰好用完所给多重边集，且各闭路的值依次相乘得到指定的群元素。 -/
inductive Cover (π : G →* Q) : Multiset (Q × G) → G → Prop
  | empty : Cover π 0 1
  | add (q : Q) (w : List G) {m : Multiset (Q × G)} {z : G} :
      π w.prod = 1 → Cover π m z → Cover π (edges π q w + m) (w.prod * z)

theorem main :
    (∀ (G Q : Type) [Group G] [Group Q] [Fintype Q] (π : G →* Q),
      π.ker ≤ Subgroup.center G →
      (∀ (m : Multiset (Q × G)) (x y : G), Cover π m x → Cover π m y → x = y) ∧
      (∀ w : List G, Cover π (∑ q : Q, edges π q w) (w.prod ^ Fintype.card Q))) ∧
    (∀ (G : Type) [Group G] (C : Subgroup G), C ≤ Subgroup.center G → C.index ≠ 0 →
      ∀ g h : G, g ^ C.index ∈ C ∧ (g * h) ^ C.index = g ^ C.index * h ^ C.index) := by
  sorry

end OMA.S_mo_118102_c2
