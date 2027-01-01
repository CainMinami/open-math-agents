-- corrects: mo-234844
import Mathlib

/-!
# 多维变分积分的 Bellman 原理
原题 https://mathoverflow.net/questions/234844

在柱域 [a,b] × K 上沿第一条空间坐标切片。状态是整个截面的函数，
代价使用所有空间方向的 Fréchet 导数。允许连续场在有限个截面处有折角。
两端和任意指定的侧边 B 取给定的 Dirichlet 数据。

值函数只在可达状态上使用。除了有限步递推，还给出最优性的充要条件和
无穷小的 Bellman 最小值条件。后者用右下 Dini 导数，允许值函数不光滑。
-/

namespace OMA.S_mo_234844_c2
open Set MeasureTheory Filter
open scoped Topology

abbrev Cross (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))
abbrev Space (n : ℕ) := ℝ × Cross n
abbrev Field (n : ℕ) := Space n → ℝ
abbrev Profile (n : ℕ) := Cross n → ℝ
abbrev Lag (n : ℕ) := (Space n × ℝ × (Space n →L[ℝ] ℝ)) → ℝ

variable {n : ℕ}

def traceAt (u : Field n) (t : ℝ) : Profile n := fun y => u (t, y)

noncomputable def joinAt (t : ℝ) (u v : Field n) : Field n :=
  fun x => if x.1 ≤ t then u x else v x

/-- 有限个光滑片在公共截面连续相接，法向导数可以跳跃。 -/
inductive SlabC1 : Field n → Prop
  | smooth {u : Field n} (hu : ContDiff ℝ 1 u) : SlabC1 u
  | join {u v : Field n} (t : ℝ) (hu : SlabC1 u) (hv : SlabC1 v)
      (h : traceAt u t = traceAt v t) : SlabC1 (joinAt t u v)

def admissible (a b : ℝ) (B : Set (Cross n)) (g : Field n) : Set (Field n) :=
  {u | SlabC1 u ∧ EqOn u g {x | x.1 = a ∨ x.1 = b ∨ x.2 ∈ B}}

noncomputable def density (L : Lag n) (u : Field n) (x : Space n) : ℝ :=
  L (x, u x, fderiv ℝ u x)

/-- 体积分。左端截面为零测集。 -/
noncomputable def action (L : Lag n) (K : Set (Cross n)) (s t : ℝ) (u : Field n) : ℝ :=
  ∫ x in Ioc s t ×ˢ K, density L u x

def fiber (A : Set (Field n)) (s : ℝ) (q : Profile n) : Set (Field n) :=
  {u ∈ A | traceAt u s = q}

noncomputable def value (L : Lag n) (K : Set (Cross n)) (b : ℝ) (A : Set (Field n))
    (s : ℝ) (q : Profile n) : ℝ :=
  sInf (action L K s b '' fiber A s q)

/-- 将法向导数改变 w，保留截面函数及其所有切向导数。 -/
noncomputable def sliceCost (L : Lag n) (K : Set (Cross n)) (u : Field n)
    (t : ℝ) (w : Profile n) : ℝ :=
  ∫ y in K, L ((t, y), u (t, y),
    fderiv ℝ u (t, y) + w y • ContinuousLinearMap.fst ℝ ℝ (Cross n))

/-- 对截面函数的演化加入速度 w 后，值函数的右下变化率加上截面代价。
使用扩展实数以保留无穷斜率。 -/
noncomputable def bellmanRate (V : ℝ → Profile n → ℝ) (L : Lag n)
    (K : Set (Cross n)) (u : Field n) (t : ℝ) (w : Profile n) : EReal :=
  liminf (fun s => ((slope (fun r => V r (traceAt u r + (r - t) • w)) t s +
    sliceCost L K u t w : ℝ) : EReal)) (𝓝[>] t)

/-- 对任意维数至少为二的柱域和连续 Lagrangian，给出所有可达状态的递推式。
一个场最优当且仅当它在每一段上都实现递推等式。在最优场上，除有限多个
截面外，剩余价值的导数等于负截面代价，且在全部允许的法向速度中，
实际速度使 Bellman 表达式达到最小值零。 -/
theorem main : ∀ {n : ℕ} (L : Lag n) (K B : Set (Cross n)) (a b : ℝ) (g : Field n),
    Continuous L → IsCompact K → a < b →
    let A := admissible a b B g
    let V := value L K b A
    A.Nonempty → BddBelow (action L K a b '' A) →
    (∀ s t : ℝ, a ≤ s → s ≤ t → t ≤ b → ∀ q : Profile n, (fiber A s q).Nonempty →
      V s q = sInf ((fun v => action L K s t v + V t (traceAt v t)) '' fiber A s q)) ∧
    (∀ u ∈ A, IsMinOn (action L K a b) A u ↔
      ∀ s t : ℝ, a ≤ s → s ≤ t → t ≤ b →
        V s (traceAt u s) = action L K s t u + V t (traceAt u t)) ∧
    (∀ u ∈ A, IsMinOn (action L K a b) A u →
      ∃ F : Set ℝ, F.Finite ∧ ∀ t ∈ Ioo a b, t ∉ F →
        HasDerivAt (fun s => V s (traceAt u s)) (-sliceCost L K u t 0) t ∧
        IsLeast (bellmanRate V L K u t '' {w | ContDiff ℝ 1 w ∧ EqOn w 0 B}) 0) := by sorry

end OMA.S_mo_234844_c2
