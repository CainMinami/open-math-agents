-- corrects: mo-358657
import Mathlib

/-!
MathOverflow 358657，https://mathoverflow.net/questions/358657

排序置换把名次送到顶点标号。记录只包含临界旋转和跨过该角度时的
跳变置换。用等价关系表述商集上的单射性，允许旋转记录的角度原点
整体平移，并允许沿边界改变起点或遍历方向。
-/

namespace OMA.S_mo_358657_c2

abbrev Point := ℝ × ℝ

noncomputable def along (a b : Point) (t : ℝ) : Point :=
  ((1 - t) * a.1 + t * b.1, (1 - t) * a.2 + t * b.2)

/-- 每条边包含起点、去掉终点。这样相邻边也不能回折重叠。 -/
def Simple {n : ℕ} [NeZero n] (p : Fin n → Point) : Prop :=
  ∀ i j : Fin n, i ≠ j → ∀ s t : ℝ, 0 ≤ s → s < 1 → 0 ≤ t → t < 1 →
    along (p i) (p (i + 1)) s ≠ along (p j) (p (j + 1)) t

def Polygon (n : ℕ) [NeZero n] :=
  {p : Fin n → Point // Simple p ∧ Function.Injective (fun i => (p i).1)}

/-- 单位复数表示平面旋转，取旋转后的横坐标。 -/
noncomputable def proj (r : Circle) (v : Point) : ℝ :=
  (r : ℂ).re * v.1 - (r : ℂ).im * v.2

/-- 对不同的 i、j，在通过它们的直线上，i、j 是否占据互为镜像的名次。
原横坐标互异，故可用它给直线上的点排序。 -/
def Mirrored {n : ℕ} (p : Fin n → Point) (i j : Fin n) : Prop :=
  let line := Finset.univ.filter fun k =>
    ((p k).2 - (p i).2) * ((p j).1 - (p i).1) =
    ((p j).2 - (p i).2) * ((p k).1 - (p i).1)
  (line.filter fun k => (p k).1 < (p i).1).card =
    (line.filter fun k => (p j).1 < (p k).1).card

/-- 临界角前后，横坐标相等的每一块独立反转，块间次序不变。
因此 σ₊ σ₋⁻¹ 的非平凡换位恰为各块内的镜像对。只规定非对角项，
奇数块的中点与单点块均由置换固定。 -/
def rotationOrder {n : ℕ} [NeZero n] (p : Polygon n) :
    Set (Circle × Equiv.Perm (Fin n)) :=
  {w | w.2 ≠ 1 ∧ ∀ i j, i ≠ j →
    (w.2 i = j ↔ proj w.1 (p.val i) = proj w.1 (p.val j) ∧ Mirrored p.val i j)}

def BoundaryOrder {n : ℕ} [NeZero n] (e : Equiv.Perm (Fin n)) : Prop :=
  ∃ k : Fin n, (∀ i, e i = k + i) ∨ (∀ i, e i = k - i)

def SameRecord {n : ℕ} [NeZero n] (p q : Polygon n) : Prop :=
  ∃ (s : Circle) (e : Equiv.Perm (Fin n)), BoundaryOrder e ∧
    ∀ r σ, (r, σ) ∈ rotationOrder p ↔ (s * r, e * σ * e⁻¹) ∈ rotationOrder q

/-- 复乘 a + bi（非零）给出旋转与正缩放，随后平移。 -/
def Similar {n : ℕ} [NeZero n] (p q : Polygon n) : Prop :=
  ∃ e : Equiv.Perm (Fin n), BoundaryOrder e ∧
    ∃ a b x y : ℝ, 0 < a ^ 2 + b ^ 2 ∧ ∀ i,
      q.val (e i) = (a * (p.val i).1 - b * (p.val i).2 + x,
                     b * (p.val i).1 + a * (p.val i).2 + y)

theorem main : ∀ (n : ℕ) [NeZero n], 3 ≤ n →
    ∀ p q : Polygon n, SameRecord p q → Similar p q := by sorry

end OMA.S_mo_358657_c2
