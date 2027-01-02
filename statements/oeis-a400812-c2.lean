-- corrects: oeis-a400812
import Mathlib

/-!
# OEIS A400812 的 Spectre 星形三元组

原题 https://oeis.org/A400812 。从单块 Delta 出发，按 Smith、Myers、Kaplan
和 Goodman-Strauss 的 S8/S9 替换的带标记六边形版本做 n 次膨胀。
参见 https://arxiv.org/abs/2305.17743 的图 2.2、5.1、5.3。
D F G J L P S X Y 分别是 Delta、Phi、Gamma、Theta、Lambda、Pi、Sigma、Xi、Psi。
G 表示两块 Spectre 组成的 Mystic，其他标记各表示一块。G 膨胀成一块 G
和六块单砖，单砖膨胀成一块 G 和七块单砖，分别对应 S8 和 S9。

相对内部的分解方法参考 @darylmartis 的 OMA A400813 和 @ShadowAlzazel 的 A400814。
下列数据按 Simon Tatham 的编号图 hexmap 和 specmap 转录
https://www.chiark.greenend.org.uk/~sgtatham/quasiblog/aperiodic-spectre/ 。
每个位置记录子块序号及其局部边号或顶点号。顶点 i 是边 i 的起点。
子块编号独立于标记，即使两个位置的标记相同也分别计数。

每次细分按旧面、旧边、旧顶点的相对内部划分新胞腔。单个初始面没有内部边或
内部顶点。两个子块拼合时，对向的边界要反序配对，接缝端点归旧顶点处理。
因此列表保留了每个完整交点的重数，不计超块外边界上的不完整交点。

三块同手性的全等砖绕公共点互转 120°，恰好对应三块砖的同号 120° 顶点重合。
这里用直边模型标记角。三块砖在该点的内角相等且合为一周；反过来，同号角
的两条边确定砖的朝向，三个这样的扇区依次相差 120°。
这样的三块砖必属于三个不同的六边形，因为 Mystic 内的两块砖没有重合的同号角。
三块不同的六边形只能在完整顶点相接，边的内部只有两侧。
在 specmap 中，G 的角 3 是两个直角的并，S 的角 1 是折返线的尖端，
折返线根部是直角。这些位置均不能提供星形三元组的 120° 角。
下文使用全部实体顶点的角度与对应表，不预设哪几种交点会出现。
-/

namespace OMA.S_oeis_a400812_c2

inductive Hex where
  | D | F | G | J | L | P | S | X | Y
  deriving DecidableEq

abbrev Side := Fin 6
abbrev Sector := Hex × Side
abbrev Site (k : ℕ) := Fin k × Side

/-- 一张替换图。每条外侧链由第一条子边及其后的子边列表组成。 -/
structure Patch where
  size : ℕ
  tiles : Vector Hex size
  seams : List (Site size × Site size)
  junctions : List (List (Site size))
  rim : Vector (Site size × List (Site size)) 6

/-- 除 Gamma 外，八个位置的内部拼法相同，外侧分段和子块标记随母块变化。 -/
def ordinary (tiles : Vector Hex 8) (rim : Vector (Site 8 × List (Site 8)) 6) : Patch :=
  ⟨8, tiles,
    [((0,0),(2,5)), ((0,1),(3,5)), ((0,2),(1,0)), ((1,1),(3,4)),
     ((2,2),(4,1)), ((2,3),(5,1)), ((2,4),(3,0)), ((3,1),(5,0)),
     ((3,2),(6,0)), ((4,0),(5,2)), ((5,4),(7,1)), ((5,5),(6,1)),
     ((6,2),(7,0))],
    [[(0,1),(2,5),(3,0)], [(0,2),(1,1),(3,5)], [(2,3),(4,1),(5,2)],
     [(2,4),(3,1),(5,1)], [(3,2),(5,0),(6,1)], [(5,5),(6,2),(7,1)]], rim⟩

def patch : Hex → Patch
  | .D => ordinary #v[.F,.P,.G,.S,.X,.D,.F,.X]
    #v[((4,3),[(4,2),(2,1)]), ((2,0),[(0,5),(0,4),(0,3),(1,5)]), ((1,4),[(1,3)]),
     ((1,2),[(3,3),(6,5),(6,4)]), ((6,3),[(7,5),(7,4)]), ((7,3),[(7,2),(5,3),(4,5),(4,4)])]
  | .F => ordinary #v[.F,.P,.G,.S,.Y,.D,.F,.Y]
    #v[((4,2),[(2,1)]), ((2,0),[(0,5),(0,4),(0,3),(1,5)]), ((1,4),[(1,3)]),
     ((1,2),[(3,3),(6,5),(6,4)]), ((6,3),[(7,5),(7,4),(7,3)]), ((7,2),[(5,3),(4,5),(4,4),(4,3)])]
  | .G => ⟨7, #v[.F,.X,.G,.S,.P,.D,.J],
    [((0,0),(2,5)), ((0,1),(3,5)), ((0,2),(1,0)), ((1,1),(3,4)),
     ((2,2),(4,1)), ((2,3),(5,1)), ((2,4),(3,0)), ((3,1),(5,0)),
     ((3,2),(6,0)), ((4,0),(5,2)), ((5,5),(6,1))],
    [[(0,1),(2,5),(3,0)], [(0,2),(1,1),(3,5)], [(2,3),(4,1),(5,2)],
     [(2,4),(3,1),(5,1)], [(3,2),(5,0),(6,1)]],
    #v[((4,2),[(2,1)]), ((2,0),[(0,5),(0,4)]), ((0,3),[(1,5),(1,4)]),
     ((1,3),[(1,2),(3,3),(6,5),(6,4)]), ((6,3),[(6,2),(5,4),(5,3),(4,5)]), ((4,4),[(4,3)])]⟩
  | .J => ordinary #v[.F,.P,.G,.S,.Y,.D,.F,.P]
    #v[((4,2),[(2,1)]), ((2,0),[(0,5),(0,4),(0,3),(1,5)]), ((1,4),[(1,3)]),
     ((1,2),[(3,3),(6,5),(6,4),(6,3),(7,5)]), ((7,4),[(7,3)]), ((7,2),[(5,3),(4,5),(4,4),(4,3)])]
  | .L => ordinary #v[.F,.P,.G,.S,.Y,.D,.F,.X]
    #v[((4,2),[(2,1)]), ((2,0),[(0,5),(0,4),(0,3),(1,5)]), ((1,4),[(1,3)]),
     ((1,2),[(3,3),(6,5),(6,4)]), ((6,3),[(7,5),(7,4)]), ((7,3),[(7,2),(5,3),(4,5),(4,4),(4,3)])]
  | .P => ordinary #v[.F,.Y,.G,.S,.Y,.D,.F,.X]
    #v[((4,2),[(2,1)]), ((2,0),[(0,5),(0,4)]), ((0,3),[(1,5),(1,4),(1,3)]),
     ((1,2),[(3,3),(6,5),(6,4)]), ((6,3),[(7,5),(7,4)]), ((7,3),[(7,2),(5,3),(4,5),(4,4),(4,3)])]
  | .S => ordinary #v[.L,.P,.G,.S,.X,.D,.F,.X]
    #v[((4,3),[(4,2),(2,1),(2,0),(0,5)]), ((0,4),[(0,3),(1,5)]), ((1,4),[(1,3)]),
     ((1,2),[(3,3),(6,5),(6,4)]), ((6,3),[(7,5),(7,4)]), ((7,3),[(7,2),(5,3),(4,5),(4,4)])]
  | .X => ordinary #v[.F,.Y,.G,.S,.Y,.D,.F,.P]
    #v[((4,2),[(2,1)]), ((2,0),[(0,5),(0,4)]), ((0,3),[(1,5),(1,4),(1,3)]),
     ((1,2),[(3,3),(6,5),(6,4),(6,3),(7,5)]), ((7,4),[(7,3)]), ((7,2),[(5,3),(4,5),(4,4),(4,3)])]
  | .Y => ordinary #v[.F,.Y,.G,.S,.Y,.D,.F,.Y]
    #v[((4,2),[(2,1)]), ((2,0),[(0,5),(0,4)]), ((0,3),[(1,5),(1,4),(1,3)]),
     ((1,2),[(3,3),(6,5),(6,4)]), ((6,3),[(7,5),(7,4),(7,3)]), ((7,2),[(5,3),(4,5),(4,4),(4,3)])]

inductive Cell where
  | face (t : Hex)
  | edge (a b : Sector)
  | vertex (arms : List Sector)
  deriving DecidableEq

/-- 只把同一交点的扇区按固定顺序排列，保留相同扇区的每次出现。 -/
def key (s : Sector) : ℕ :=
  let code : ℕ := match s.1 with
    | .D => 0 | .F => 1 | .G => 2 | .J => 3 | .L => 4
    | .P => 5 | .S => 6 | .X => 7 | .Y => 8
  6 * code + s.2.val

def glue (a b : Sector) : Cell :=
  if key a ≤ key b then .edge a b else .edge b a

def insertArm (a : Sector) : List Sector → List Sector
  | [] => [a]
  | b :: bs => if key a ≤ key b then a :: b :: bs else b :: insertArm a bs

def meeting (xs : List Sector) : Cell :=
  .vertex (xs.foldr insertArm [])

def label (p : Patch) (x : Site p.size) : Sector := (p.tiles.get x.1, x.2)

def inFace (p : Patch) : List Cell :=
  p.tiles.toList.map Cell.face ++
  p.seams.map (fun e => glue (label p e.1) (label p e.2)) ++
  p.junctions.map (fun v => meeting (v.map (label p)))

/-- 膨胀反转方向，所以沿母边行走时，子边 e 从局部顶点 e+1 走向 e。 -/
def path (p : Patch) (e : Side) : List (Site p.size) :=
  let r := p.rim.get e
  r.1 :: r.2

def startCorner (p : Patch) (u : Site p.size) : Sector :=
  (p.tiles.get u.1, u.2 + 1)

/-- 相邻子边若来自同一位置，则只有一个扇区，否则各贡献一个。 -/
def bends (p : Patch) (e : Side) : List (List Sector) :=
  let l := path p e
  (l.zip l.tail).map fun (u,v) =>
    if u.1 == v.1 then [label p u] else [label p u, startCorner p v]

def inEdge (p q : Patch) (i j : Side) : List Cell :=
  let edges := (path p i).zip (path q j).reverse
  let vertices := (bends p i).zip (bends q j).reverse
  edges.map (fun (u,v) => glue (label p u) (label q v)) ++
  vertices.map (fun (u,v) => meeting (u ++ v))

def corner (s : Sector) : Sector :=
  let p := patch s.1
  startCorner p (p.rim.get s.2).1

def subdivide : Cell → List Cell
  | .face t => inFace (patch t)
  | .edge a b => inEdge (patch a.1) (patch b.1) a.2 b.2
  | .vertex xs => [meeting (xs.map corner)]

/-- specmap 各六边形角在实体 Spectre 上的顶点编号。 -/
def physical : Hex → Vector (Option (Fin 14)) 6
  | .D => #v[some 8, some 6, some 4, some 1, some 13, some 10]
  | .F => #v[some 9, some 6, some 4, some 1, some 13, some 11]
  | .G => #v[some 9, some 6, some 3, none, some 2, some 10]
  | .J => #v[some 9, some 6, some 4, some 1, some 0, some 11]
  | .L => #v[some 9, some 6, some 4, some 1, some 13, some 10]
  | .P => #v[some 9, some 6, some 3, some 1, some 13, some 10]
  | .S => #v[some 8, none, some 4, some 1, some 13, some 10]
  | .X => #v[some 9, some 6, some 3, some 1, some 0, some 11]
  | .Y => #v[some 9, some 6, some 3, some 1, some 13, some 11]

/-- 直边模型 Tile(1,1) 的内角，以度为单位。 -/
def angles : Vector ℕ 14 := #v[90, 120, 270, 120, 90, 240, 90, 240, 90, 120, 180, 120, 270, 120]

def tip (s : Sector) : Option (Fin 14) := (physical s.1).get s.2

def star : Cell → Bool
  | .vertex [u,v,w] =>
    match tip u with
    | none => false
    | some k => angles.get k == 120 && tip v == some k && tip w == some k
  | _ => false

def cells : ℕ → Cell → List Cell
  | 0, c => [c]
  | n+1, c => (subdivide c).flatMap (cells n)

/-- 第 n 层完整星形三元组的个数，每个旋转中心计一次。 -/
def a (n : ℕ) : ℤ := (cells n (.face .D)).countP star

/-- OEIS A057080，采用该条目的二阶递推定义。 -/
def A057080 : ℕ → ℤ
  | 0 => 1
  | 1 => 9
  | n+2 => 8 * A057080 (n+1) - A057080 n

/-- OEIS A099919，F(3) + F(6) + ⋯ + F(3n)。 -/
def A099919 (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range n, (Nat.fib (3 * (i+1)) : ℤ)

/-- 生成函数在整数系数形式幂级数环中清分母，Fibonacci 公式两边同乘 2。 -/
theorem main :
    (∀ n : ℕ, 5 ≤ n →
      a n = 13 * a (n-1) - 44 * a (n-2) + 28 * a (n-3) + 5 * a (n-4) - a (n-5)) ∧
    (let x := (PowerSeries.X : PowerSeries ℤ)
     PowerSeries.mk a * ((1 - x) * (1 - 8*x + x^2) * (1 - 4*x - x^2)) =
       4 * x^3 * (7 + 2*x)) ∧
    (∀ n : ℕ, 1 ≤ n →
      2 * a n = 2 * A057080 (n-1) - ((Nat.fib (3*n+2) : ℤ) - 3) ∧
      a n = A057080 (n-1) - A099919 n + 1) := by sorry

end OMA.S_oeis_a400812_c2
