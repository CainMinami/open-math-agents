-- corrects: mo-231932
import Mathlib

/-!
原题见 https://mathoverflow.net/questions/231932 。

用以下坐标描述无限三正则树。顶点 (n,k) 的父节点为 (n-1,⌊k/2⌋)，
两个子节点为 (n+1,2k) 和 (n+1,2k+1)。任意两条祖先链最终都沿 k = 0
的主轴向下延伸并相交，故图连通。若存在环，环上高度最大的顶点将有
两个父节点，矛盾。每条边用高度较大的端点编号。自同构可以改变高度，
也可以交换一条边的两端。

移位采用预合成给出的右作用。按保测动力系统的惯例，同构、等变性和
因子映射的相等均按几乎处处理解。
-/

open MeasureTheory ProbabilityTheory

namespace OMA.S_mo_231932_c2

abbrev V := ℤ × ℕ
abbrev E := V

def up (v : V) : V := (v.1 - 1, v.2 / 2)
def leftChild (v : V) : V := (v.1 + 1, 2 * v.2)
def rightChild (v : V) : V := (v.1 + 1, 2 * v.2 + 1)
def incident (v : V) : Finset E := {v, leftChild v, rightChild v}

/-- 树的全体自同构，同时记录顶点置换和诱导的边置换。
最后一个条件写明每个顶点的三条关联边如何随之变换。 -/
structure Aut where
  vert : Equiv.Perm V
  edge : Equiv.Perm E
  ends : ∀ e : E, (edge e = vert e ∧ up (edge e) = vert (up e)) ∨
    (edge e = vert (up e) ∧ up (edge e) = vert e)
  stars : ∀ v, (incident v).map edge.toEmbedding = incident (vert v)

abbrev X := E → unitInterval
abbrev Y := E → Bool

def shift {B : Type} (g : Aut) (x : E → B) : E → B := fun e => x (g.edge e)
def diag {A : Type} (g : Aut) (w : Y × (E → A)) := (shift g w.1, shift g w.2)

noncomputable def source : Measure X :=
  Measure.infinitePi (fun _ : E => (volume : Measure unitInterval))

noncomputable def target (p : unitInterval) : Measure Y :=
  Measure.infinitePi (fun _ : E => bernoulliMeasure true false p)

theorem main : ∀ p : unitInterval, 0 < p → p < 1 →
    ∀ f : X → Y, MeasurePreserving f source (target p) →
    (∀ g : Aut, ∀ᵐ x ∂source, f (shift g x) = shift g (f x)) →
    ∃ (A : Type) (_ : MeasurableSpace A) (m : Measure (E → A)),
      IsProbabilityMeasure m ∧ (∀ g : Aut, MeasurePreserving (shift g) m m) ∧
      ∃ (h : X → Y × (E → A)) (k : Y × (E → A) → X),
        MeasurePreserving h source ((target p).prod m) ∧ Measurable k ∧
        (∀ᵐ x ∂source, k (h x) = x) ∧ (∀ᵐ w ∂(target p).prod m, h (k w) = w) ∧
        (∀ g : Aut, ∀ᵐ x ∂source, h (shift g x) = diag g (h x)) ∧
        (∀ᵐ x ∂source, f x = (h x).1) := by sorry

end OMA.S_mo_231932_c2
