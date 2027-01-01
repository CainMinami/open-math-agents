-- corrects: mo-83241
import Mathlib

/-!
MathOverflow 83241，Waterhouse《Introduction to Affine Group Schemes》14.4。

有限群概形的坐标环是有限维交换 Hopf 代数。对这样的 Artin 环，谱连通等价于
环为局部环。结论中的同构只要求保持 k-代数结构，因而给出底层 k-概形的同构。
没有假设余乘法余交换，也没有给右边指定群律。空指标集包括平凡群概形。
-/

namespace OMA.S_mo_83241_c2

theorem main :
    ∀ (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
      (A : Type) [CommRing A] [HopfAlgebra k A]
      [FiniteDimensional k A] [IsLocalRing A],
      ∃ (ι : Type) (_ : Fintype ι) (e : ι → ℕ), (∀ i, 0 < e i) ∧
        Nonempty (A ≃ₐ[k] (MvPolynomial ι k ⧸
          Ideal.span (Set.range fun i => (MvPolynomial.X i : MvPolynomial ι k) ^ (p ^ e i)))) := by
  sorry

end OMA.S_mo_83241_c2
