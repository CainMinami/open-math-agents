-- corrects: oeis-a275917
import Mathlib

/-!
# OEIS A275917 与 A140101 的游程递推

采用 Dekking、Shallit 和 Sloane 在《Queens in exile》第 2 节公式 (2)
给出的螺旋贪心皇后等价定义。两组已占直线分别记录坐标绝对值 X,Y 和
对角线参数 M=Y-X,P=Y+X。中心皇后占据两组中的 0。

对每个放有皇后的非中心壳层，第一枚皇后在含 2Y 格的第一边上，距起点 M-1 格。
ray n j 对应 A273059(4n+1+j)，其中 ray n 0 即 A275917(n)。
A140101 的壳号从 Y(1)=2 开始取差分。每个 A275925 字母 r 表示
连续 r 个 3 再接一个 2。每次替换至少使词长增至四倍，因此所有代的前缀
覆盖任意长度。第二个结论用同一个替换词直接计算各射线。

https://oeis.org/A275917
https://oeis.org/A140101
https://oeis.org/A275925
https://arxiv.org/abs/1907.09120
-/

namespace OMA.S_oeis_a275917_c2

noncomputable def mex (s : Finset ℕ) : ℕ := sInf {n : ℕ | n ∉ s}

noncomputable def board : ℕ → Finset ℕ × Finset ℕ
  | 0 => ({0}, {0})
  | n + 1 =>
    let s := board n
    let x := mex s.1
    let m := mex s.2
    let y := x + m
    (insert x (insert y s.1), insert m (insert (x + y) s.2))

noncomputable def shell (n : ℕ) : ℕ := mex (board n).1 + mex (board n).2

def cell (y m j : ℕ) : ℕ := (2 * y - 1)^2 + (m - 1) + 2 * y * j

noncomputable def ray (n j : ℕ) : ℕ := cell (shell n) (mex (board n).2) j

inductive Letter where
  | three | five | six

open Letter

def substWord : Letter → List Letter
  | three => [three, six, five, six]
  | five => [three, six, five, six, five, six]
  | six => [three, six, five, six, six, five, six]

def gen : ℕ → List Letter
  | 0 => [three]
  | k + 1 => (gen k).flatMap substWord

def run : Letter → List ℕ
  | three => [3, 3, 3, 2]
  | five => [3, 3, 3, 3, 3, 2]
  | six => [3, 3, 3, 3, 3, 3, 2]

def dy : Letter → ℕ
  | three => 2
  | five | six => 3

def dm : Letter → ℕ
  | five => 2
  | three | six => 1

theorem main :
    ∀ k : ℕ,
      (∀ d : List ℕ, d <+: (gen k).flatMap run → shell d.length = 2 + d.sum) ∧
      (∀ p : List Letter, p <+: gen k → p ≠ [] → ∀ j : ℕ, j < 4 →
        ray (p.length - 1) j = cell (p.map dy).sum (p.map dm).sum j) := by sorry

end OMA.S_oeis_a275917_c2
