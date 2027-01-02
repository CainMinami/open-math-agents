-- corrects: mo-105715
import Mathlib

/-!
# Functions with null derivative
https://mathoverflow.net/questions/105715

原题中“是否令人惊讶”属于主观判断。这里独立证明有理数上的存在性，
不指定为 Minkowski 问号函数。对一般拓扑域，先给出零导数推出常值的
必要条件，再刻画带序拓扑的有序域情形，最后构造连通 Hausdorff 拓扑域上的反例。
-/

namespace OMA.S_mo_105715_c2

open Filter Topology

/-- 存在非常值自映射，其差商在每一点的去心邻域中趋于零。 -/
def HasFlatMap (K : Type) [Field K] [TopologicalSpace K] : Prop :=
  ∃ f : K → K, (∃ x y, f x ≠ f y) ∧
    ∀ x, Tendsto (fun y => (f y - f x) / (y - x)) (𝓝[≠] x) (𝓝 0)

theorem main :
    (∃ f : ℚ → ℚ, StrictMono f ∧ ∀ x, HasDerivAt f 0 x) ∧
    (∀ (K : Type) [Field K] [TopologicalSpace K] [T2Space K]
      [IsTopologicalDivisionRing K], ¬ HasFlatMap K → ConnectedSpace K ∧ CharZero K) ∧
    (∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      [TopologicalSpace K] [OrderTopology K], ¬ HasFlatMap K ↔ ConnectedSpace K) ∧
    (∃ (K : Type) (_ : Field K) (_ : TopologicalSpace K),
      T2Space K ∧ IsTopologicalDivisionRing K ∧ ConnectedSpace K ∧ HasFlatMap K) := by sorry

end OMA.S_mo_105715_c2
