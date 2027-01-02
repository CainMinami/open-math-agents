-- corrects: mo-31373
import Mathlib

/-!
# 拟不可约满射的一个文献应用

Jose Capco 在 https://mathoverflow.net/questions/31373 询问这种满射在别处有何应用。
这里给出一个肯定答案，形式化下列论文用来排除某些 Hausdorff 空间的必要条件。

A. J. Lazar 与 D. W. B. Somerset, *Irreducible quotient maps from locally compact
separable metric spaces*, Topology and its Applications 317 (2022), 108161.
https://doi.org/10.1016/j.topol.2022.108161
预印本 https://arxiv.org/pdf/2201.07027#page=12 的 §4，Corollary 4.2 后、Example 4.3 前的论断。

论文把原帖的拟不可约满射称为 irreducible surjection。作者研究哪些空间可由
局部紧可分度量空间经这样的商映射得到。Examples 1.6 中的商映射确实可以不闭。
他们证明，能这样表示的 Hausdorff 空间中，紧型点必定序列稠密，并据此在
Example 4.3 排除了一种商空间。下面的 main 表述这一应用中的一般必要条件。
-/

namespace OMA.S_mo_31373_c2

open Filter Topology TopologicalSpace

/-- 原帖的定义，不要求映射为闭映射。 -/
def QuasiIrreducible {Y X : Type} [TopologicalSpace Y] [TopologicalSpace X]
    (q : Y → X) : Prop :=
  Continuous q ∧ Function.Surjective q ∧
    ∀ C : Set Y, IsClosed C → q '' C = Set.univ → C = Set.univ

/-- Lazar 与 Somerset 所说的 irreducible type。 -/
def IsOfIrreducibleType (X : Type) [TopologicalSpace X] : Prop :=
  ∃ (Y : Type) (_ : MetricSpace Y) (_ : LocallyCompactSpace Y) (_ : SeparableSpace Y)
    (q : Y → X), QuasiIrreducible q ∧ IsQuotientMap q

/-- 所有收敛到该点的序列最终都落在同一个紧集内。 -/
def IsOfCompactType {X : Type} [TopologicalSpace X] (x : X) : Prop :=
  ∃ K : Set X, IsCompact K ∧
    ∀ u : ℕ → X, Tendsto u atTop (𝓝 x) → ∀ᶠ n in atTop, u n ∈ K

/-- 每一点都是一个紧型点序列的极限。 -/
theorem main :
    ∀ (X : Type) [TopologicalSpace X] [T2Space X], IsOfIrreducibleType X →
      seqClosure {x : X | IsOfCompactType x} = Set.univ := by sorry

end OMA.S_mo_31373_c2
