-- corrects: mo-382704
import Mathlib

open AlgebraicGeometry CategoryTheory

namespace OMA.S_mo_382704_c2

/-- Gathmann 讲义推论 4.2.7 证明中第 57 页的第一个等式。
仿射目标 Y 的坐标环为 B，b 是截面方程在 B 中的剩余类。结构态射 π 使 X 成为
k 上的簇。要求 f 为支配态射，且每个闭点的纤维都有相同的自然数维数 n，因而非空。
C 为零点集 Z 的任一不可约分支。用特化序的 Krull 维数度量整个原像，允许它可约。 -/
theorem main :
    ∀ (k : Type) [Field k] [IsAlgClosed k]
      (B : Type) [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
      (X : Scheme.{0}) [IsIntegral X]
      (f : X ⟶ Spec (CommRingCat.of B)) [IsDominant f],
      let π := f ≫ Spec.map (CommRingCat.ofHom (algebraMap k B))
      ∀ [LocallyOfFiniteType π] [QuasiCompact π] [IsSeparated π]
        (n : ℕ), (∀ y : Spec (CommRingCat.of B), IsClosed ({y} : Set _) →
          Order.krullDim (f ⁻¹' {y}) = n) →
        ∀ b : B, let Z : Set (Spec (CommRingCat.of B)) := PrimeSpectrum.zeroLocus {b}
        Z.Nonempty → Z ≠ Set.univ →
        ∀ C ∈ irreducibleComponents Z,
          Order.krullDim (f ⁻¹' (Subtype.val '' C)) + 1 = Order.krullDim X := by
  sorry

end OMA.S_mo_382704_c2
