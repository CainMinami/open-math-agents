-- corrects: oeis-a302647
import Mathlib

namespace OMA.S_oeis_a302647_c2

/-!
OEIS A302647，https://oeis.org/A302647

用平面中的简单连续弧画边，禁止三条边的内部交于同一点。
用有限点集覆盖所有内部交点，取其基数的最小值。相切也计入，
允许覆盖集有多余点不会改变最小值。哑铃图由两份完全图和连接
两个 0 号顶点的一条桥组成。

rooted 表示可以在完全图的像上另选坐标，使指定顶点位于支撑线上。
实际画法中该点不必在外面。这个条件保留所有通常的折线画法：
在根附近取一个只含入射线段的小圆盘，按圆周顺序把有限条射线
压入一个开半平面（在同心圆上逐渐过渡到恒等映射）。此时可在
另一侧取一个只在根接触图的小闭圆盘。以盘心作反演，图便位于
圆内且根在圆周上，再作刚体运动即可。两份图各自的坐标变换
只作用于自身的像。下面在同一画法模型下陈述 Guy 猜想和结论。
-/

abbrev Pt := ℝ × ℝ
abbrev Arc := unitInterval → Pt
abbrev Edge (m : ℕ) := {e : Fin (m+1) × Fin (m+1) // e.1 < e.2}

def inside (f : Arc) (p : Pt) : Prop :=
  ∃ t : unitInterval, t ≠ 0 ∧ t ≠ 1 ∧ f t = p

structure Clique (m : ℕ) where
  v : Fin (m+1) → Pt
  e : Edge m → Arc
  distinct : Function.Injective v
  start : ∀ i, e i 0 = v i.val.1
  finish : ∀ i, e i 1 = v i.val.2
  cont : ∀ i, Continuous (e i)
  simple : ∀ i, Function.Injective (e i)
  avoids : ∀ i j, ¬ inside (e i) (v j)
  triple : ∀ i j k p, inside (e i) p → inside (e j) p → inside (e k) p →
    i = j ∨ i = k ∨ j = k

variable {m : ℕ}

def traceSet (D : Clique m) : Set Pt :=
  {p | (∃ j, D.v j = p) ∨ ∃ i t, D.e i t = p}

def hit (D : Clique m) (p : Pt) : Prop := ∃ i, inside (D.e i) p

def crossAt (D : Clique m) (p : Pt) : Prop :=
  ∃ i j, i ≠ j ∧ inside (D.e i) p ∧ inside (D.e j) p

def rooted (D : Clique m) : Prop :=
  ∃ f : Pt → Pt, ContinuousOn f (traceSet D) ∧ Set.InjOn f (traceSet D) ∧
    f (D.v 0) = (0,0) ∧ ∀ p ∈ traceSet D, (f p).1 ≤ 0

def cliqueCost (m k : ℕ) : Prop :=
  ∃ (D : Clique m) (s : Finset Pt), rooted D ∧
    (∀ p, crossAt D p → p ∈ s) ∧ s.card = k

structure Barbell (m : ℕ) where
  L : Clique m
  R : Clique m
  b : Arc
  leftRoot : rooted L
  rightRoot : rooted R
  start : b 0 = L.v 0
  finish : b 1 = R.v 0
  cont : Continuous b
  simple : Function.Injective b
  lv : ∀ i, L.v i ∉ traceSet R ∧ ¬ inside b (L.v i)
  rv : ∀ i, R.v i ∉ traceSet L ∧ ¬ inside b (R.v i)
  lc : ∀ p, crossAt L p → p ∉ traceSet R ∧ ¬ inside b p
  rc : ∀ p, crossAt R p → p ∉ traceSet L ∧ ¬ inside b p
  triple : ∀ p, hit L p → hit R p → ¬ inside b p

def barbellCost (m k : ℕ) : Prop :=
  ∃ (B : Barbell m) (s : Finset Pt), (∀ p, crossAt B.L p ∨ crossAt B.R p ∨
    (hit B.L p ∧ hit B.R p) ∨ (inside B.b p ∧ (hit B.L p ∨ hit B.R p)) →
    p ∈ s) ∧ s.card = k

/-- 参数 m 表示 K_(m+1)，从 K₁ 开始。 -/
def Guy : Prop := ∀ m : ℕ, IsLeast {k | cliqueCost m k}
  (((m+1)/2) * (m/2) * ((m-1)/2) * ((m-2)/2) / 4)

def a (n : ℕ) : ℤ :=
  (2 * (n : ℤ)^2 * ((n : ℤ)^2 - 3) -
    (2 * (n : ℤ)^2 + 1) * (-1)^n + 1) / 64

theorem main : Guy → ∀ n : ℕ, 1 ≤ n →
    IsLeast {z : ℤ | ∃ k, barbellCost (n+1) k ∧ z = k} (a n) := by sorry

end OMA.S_oeis_a302647_c2
