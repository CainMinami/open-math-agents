-- corrects: mo-92067
import Mathlib

/-!
MathOverflow 92067. 等间隔采样，时间单位为采样间隔。用一个周期内的两个
跳变位置表示任意相位，包括高平台跨过周期边界的情形。用户给定周期搜索区间
和仪器电流上下限，先截幅抑制尖峰，再拟合两电平方波。目标是采样网格上的
最小二乘拟合。周期的倍数可能同样合适，按周期从小到大扫描并保留先遇到的解。
-/
namespace OMA.S_mo_92067_c2

structure Edges where
  period : ℕ
  left : ℕ
  right : ℕ

def Valid (lo hi : ℕ) (e : Edges) : Prop :=
  lo ≤ e.period ∧ e.period ≤ hi ∧ e.left < e.right ∧ e.right < e.period

def inside (e : Edges) (i : ℕ) : Bool :=
  decide (e.left ≤ i % e.period ∧ i % e.period < e.right)

structure Fit where
  edges : Edges
  highInside : Bool
  plateau : ℚ
  sleep : ℚ

def Fit.width (f : Fit) : ℕ :=
  let w := f.edges.right - f.edges.left
  if f.highInside then w else f.edges.period - w

def Fit.gap (f : Fit) : ℕ := f.edges.period - f.width

def Fit.duty (f : Fit) : ℚ := (f.width : ℚ) / f.edges.period

def Fit.predict (f : Fit) (i : ℕ) : ℚ :=
  if inside f.edges i = f.highInside then f.plateau else f.sleep

def clip (a b x : ℚ) : ℚ := max a (min b x)

def loss {n : ℕ} (y : Fin n → ℚ) (f : Fit) : ℚ :=
  ∑ i, (y i - f.predict i.val)^2

def groupMean {n : ℕ} (y : Fin n → ℚ) (e : Edges) (c : Bool) : ℚ :=
  let s := Finset.univ.filter (fun i : Fin n => inside e i.val = c)
  (∑ i ∈ s, y i) / s.card

def fitEdges {n : ℕ} (y : Fin n → ℚ) (e : Edges) : Fit :=
  let u := groupMean y e true
  let v := groupMean y e false
  if v ≤ u then ⟨e, true, u, v⟩ else ⟨e, false, v, u⟩

def candidates (lo hi : ℕ) : List Edges :=
  (List.range' lo (hi + 1 - lo)).flatMap fun p =>
    (List.range p).flatMap fun r =>
      (List.range r).map fun l => (⟨p, l, r⟩ : Edges)

/-- 每个周期 p 检查 p(p-1)/2 个边界对，每对只需常数次扫描样本。 -/
def estimate {n : ℕ} (lo hi : ℕ) (a b : ℚ) (raw : Fin n → ℚ) : Fit :=
  let y := fun i => clip a b (raw i)
  (candidates lo hi).foldl (fun best e =>
    let f := fitEdges y e
    if loss y f < loss y best then f else best) (fitEdges y ⟨lo, 0, 1⟩)

theorem main : ∀ (n lo hi : ℕ) (a b : ℚ) (raw : Fin n → ℚ),
    2 ≤ lo → lo ≤ hi → hi ≤ n → a ≤ b →
    let y := fun i => clip a b (raw i)
    let f := estimate lo hi a b raw
    Valid lo hi f.edges ∧ 0 < f.width ∧ 0 < f.gap ∧
    f.width + f.gap = f.edges.period ∧ 0 < f.duty ∧ f.duty < 1 ∧
    a ≤ f.sleep ∧ f.sleep ≤ f.plateau ∧ f.plateau ≤ b ∧
    f.plateau = groupMean y f.edges f.highInside ∧
    f.sleep = groupMean y f.edges (!f.highInside) ∧
    ∀ g : Fit, Valid lo hi g.edges → loss y f ≤ loss y g := by sorry

end OMA.S_mo_92067_c2
