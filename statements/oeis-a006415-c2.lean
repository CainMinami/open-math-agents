-- corrects: oeis-a006415
import Mathlib

namespace OMA.S_oeis_a006415_c2

/-!
# OEIS A006415，Sean A. Irvine 的猜想
https://oeis.org/A006415

采用生成树轮廓编码，参见 Bernardi 与 Chapuy，arXiv:1001.1592，命题 3.5。
沿生成树的边界从根半边开始走，将同一条边的两个半边配成一条弦。
n 条蓝弦是生成树的边，互不交叉，其余三条红弦对应非树边。
反过来，设 τ 是半边按轮廓次序的循环后继，T 是蓝弦对应的对换之积，
则顶点旋转置换为 τ T，边置换由两色弦共同给出，首个半边为根。
蓝弦把圆盘分为 n+1 块，区域之间以蓝弦为边的对偶树就是指定的生成树。
故总边数为 n+3，顶点数为 n+1，根已固定线性次序，无须再除旋转对称数。

收缩生成树后得到只有三条红弦的单顶点地图。三条弦的可定向地图亏格至多为一，
且平面情形恰为无交叉，故存在红弦交叉恰好表示环面情形，此时有两个面。

这里使用 Walsh 与 Lehman 在 Counting rooted maps by genus III 中的地图不可分性。
沿顶点循环次序切成两个连续非空块后若地图断开，两侧的边在树轮廓中各占一个
配对封闭区间。反之，在配对封闭的真区间内，每条经过的树边都走了两个方向，
所以入口和出口在同一顶点，在这两个角切开即可分离。等价地，弦的相交图连通。
事实上封闭区间没有弦与外部交叉，而一个连通分量之外的每个分量都落在该分量
的某个间隙内，故若不连通就有非空且配对封闭的真区间。

按出现顺序给红半边编号 0 至 5，间隙 i 前面有 i 个红半边。根切口区分间隙
0 和 6。连接间隙 i、j 的蓝弦与一条红弦交叉，当且仅当 [i,j) 恰含其一个端点。
同间隙的弦和 (0,6) 都孤立，故只需考虑六条短边 (i,i+1) 及七边形的对角线。
给定重数后，每个间隙内的无交叉次序唯一，按反向循环次序访问其余间隙，
平行弦的两端逆序配对。由七边形的三角剖分，互不交叉的对角线至多四种。
短边只与一条红弦交叉，平行弦有相同的红弦邻居，故只需在骨架上检查连通性。
-/

abbrev Chord := ℕ × ℕ

def interlaces (a b : Chord) : Bool :=
  decide (a.1 < b.1 ∧ b.1 < a.2 ∧ a.2 < b.2) ||
  decide (b.1 < a.1 ∧ a.1 < b.2 ∧ b.2 < a.2)

def meetsRed (d r : Chord) : Bool :=
  decide (d.1 ≤ r.1 ∧ r.1 < d.2) != decide (d.1 ≤ r.2 ∧ r.2 < d.2)

/-- 每步取最小的未配对半边，枚举它的搭档。 -/
def pairings : ℕ → List ℕ → List (List Chord)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs => xs.flatMap fun y =>
      (pairings k (xs.erase y)).map fun p => (x,y) :: p

def toroidal : List (List Chord) :=
  (pairings 3 (List.range 6)).filter fun p =>
    p.any fun a => p.any (interlaces a)

def diagonals : List Chord :=
  (List.range 7).flatMap fun i =>
    ((List.range 7).filter fun j => decide (i + 2 ≤ j ∧ j ≤ i + 5)).map fun j => (i,j)

/-- 逐条选择是否加入对角线，仅保留互不交叉的集合。 -/
def supports : List Chord → List (List Chord)
  | [] => [[]]
  | d :: ds =>
    let rest := supports ds
    rest ++ ((rest.filter fun s => !(s.any (interlaces d))).map (d :: ·))

/-- 每条蓝弦都须与红弦交叉。在三条红弦之间，交叉或有共同蓝邻居就连边。
这个三顶点图连通当且仅当它没有孤立点。 -/
def nonseparable (red blue : List Chord) : Bool :=
  (blue.all fun d => red.any (meetsRed d)) &&
  (red.all fun a => red.any fun b =>
    interlaces a b || (a != b && blue.any fun d => meetsRed d a && meetsRed d b))

/-- 轮廓骨架由红弦配对和蓝色对角线集合组成，各自按固定次序排列。 -/
def skeletons : List (List Chord × List Chord) :=
  (toroidal.product (supports diagonals)).filter fun c => nonseparable c.1 c.2

/-- 每种已选对角线先放一条树边。额外树边的多重集中，左侧的六个符号
代表六条短边，右侧的符号按骨架次序代表已选的对角线。 -/
abbrev TreeRootedMap (n : ℕ) :=
  Σ c : ↥skeletons.toFinset, PLift (c.val.2.length ≤ n) ×
    Sym (Fin 6 ⊕ Fin c.val.2.length) (n - c.val.2.length)

theorem main : ∀ n : ℕ, Nat.card (TreeRootedMap n) =
    4 * Nat.choose (n + 4) n +
    (if 1 ≤ n then 84 * Nat.choose (n + 4) (n - 1) else 0) +
    (if 2 ≤ n then 456 * Nat.choose (n + 4) (n - 2) else 0) +
    (if 3 ≤ n then 996 * Nat.choose (n + 4) (n - 3) else 0) +
    (if 4 ≤ n then 950 * Nat.choose (n + 4) (n - 4) else 0) +
    (if 5 ≤ n then 330 * Nat.choose (n + 4) (n - 5) else 0) := by
  sorry

end OMA.S_oeis_a006415_c2
