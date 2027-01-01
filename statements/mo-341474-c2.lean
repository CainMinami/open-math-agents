-- corrects: mo-341474
import Mathlib

/-!
# 多边形的锐角等腰三角形分割
原题 https://mathoverflow.net/questions/341474
采用 Gerhard Paseman 的圆周构造。对每个 N 边形，最少片数至多为 9(N-2)，
因此原题提出的 16 这个线性系数可以严格改进。

平面取 ℂ。用顶点和对角线树表示多边形。以一条有向边为根，沿逆时针方向
依次读出所有顶点。每个内部节点记录根边所邻的三角形，其余两边各接一棵子树。
由简单多边形三角剖分定理，每个简单多边形都有这种表示，包括凹多边形。
不要求凸性，甚至允许重叠的展开图，此时面积按重数计。

分割用逐点的绕数恒等式表示。向右作射线计有向交点，边的下端包含，上端排除，
射线起点排除。这样在切线上也统一选取一侧。对简单多边形，在边界以外
绕数就是内部的示性函数。所有小三角形均逆时针，故等式同时保证覆盖和内部
不相交。允许在边上添加新顶点，求最小值时不限制切法，也不要求保留对角线。
-/

namespace OMA.S_mo_341474_c2

noncomputable section

/-- 三个顶点的有向面积的两倍。 -/
def orient (p q r : ℂ) : ℝ :=
  (q.re - p.re) * (r.im - p.im) - (q.im - p.im) * (r.re - p.re)

/-- 边 p → q 和随后各顶点 xs 的平面多边形，按对角线递归表示。
空列表代表沿原边返回。节点只使用任意非退化逆时针三角形。 -/
inductive Polygon : ℂ → ℂ → List ℂ → Prop
  | edge (p q : ℂ) : Polygon p q []
  | join {p q r : ℂ} {xs ys : List ℂ} :
      0 < orient p q r →
      Polygon r q xs → Polygon p r ys → Polygon p q (xs ++ r :: ys)

/-- 有向边对水平射线绕数的贡献。乘以纵坐标差以免除法。 -/
def crossing (p q z : ℂ) : ℤ :=
  if 0 < (q.im - p.im) * ((q.re - p.re) * (z.im - p.im) - (q.im - p.im) * (z.re - p.re))
  then (if p.im ≤ z.im then 1 else 0) - (if q.im ≤ z.im then 1 else 0)
  else 0

def walk (p : ℂ) : List ℂ → ℂ → ℤ
  | [] => fun _ => 0
  | q :: xs => crossing p q + walk q xs

def winding (p q : ℂ) (xs : List ℂ) : ℂ → ℤ :=
  crossing p q + walk q (xs ++ [p])

/-- 三角形按顶点及两底角点逆时针排列。等腰三角形的两个底角总是锐角，
用余弦定理的严格不等式检验顶角。 -/
def AcuteIso (T : ℂ × ℂ × ℂ) : Prop :=
  0 < orient T.1 T.2.1 T.2.2 ∧ dist T.2.1 T.1 = dist T.2.2 T.1 ∧
    dist T.2.1 T.2.2 ^ 2 < 2 * dist T.2.1 T.1 ^ 2

def face (T : ℂ × ℂ × ℂ) : ℂ → ℤ :=
  crossing T.1 T.2.1 + crossing T.2.1 T.2.2 + crossing T.2.2 T.1

/-- 三角形内部的示性函数，边界采用与多边形一致的半开约定。 -/
def indicator (T : ℂ × ℂ × ℂ) (z : ℂ) : ℤ :=
  if face T z = 1 then 1 else 0

/-- 在每一点，包含该点的片数必须等于原多边形在该点的绕数。 -/
def Counts (P : ℂ → ℤ) : Set ℕ :=
  { k | ∃ ts : List (ℂ × ℂ × ℂ), ts.length = k ∧
    (∀ T ∈ ts, AcuteIso T) ∧ (ts.map indicator).sum = P }

theorem main : ∀ (N : ℕ) (p q : ℂ) (xs : List ℂ), 3 ≤ N → xs.length + 2 = N →
    Polygon p q xs →
    ∃ k : ℕ, IsLeast (Counts (winding p q xs)) k ∧ k ≤ 9 * (N - 2) ∧ k < 16 * N := by
  sorry

end
end OMA.S_mo_341474_c2
