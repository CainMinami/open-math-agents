-- corrects: mo-485976
import Mathlib

/-!
MathOverflow 485976，半单群代数的约化迹与中心单位
https://mathoverflow.net/questions/485976

在代数闭包上作 Wedderburn 分解。约化迹的定义是扩域后每个矩阵块的普通迹
各计一次。群基上的取值因此是绝对不可约特征标之和。结论同时断言分解存在、
该和能下降到原域且与分解无关，并给出连接两种配对的中心单位的每个系数。
-/

namespace OMA.S_mo_485976_c2

open MonoidAlgebra

/-- 分裂后各简单分量的矩阵代数。 -/
abbrev Blocks (L : Type) {n : ℕ} (d : Fin n → ℕ) :=
  ∀ i, Matrix (Fin (d i)) (Fin (d i)) L

/-- 群代数的约化迹及其对应的中心单位。 -/
theorem main : ∀ (K G : Type) [Field K] [Group G] [Finite G]
    [IsSemisimpleRing (MonoidAlgebra K G)],
    let L := AlgebraicClosure K
    (∃ (n : ℕ) (d : Fin n → ℕ), (∀ i, NeZero (d i)) ∧
      Nonempty (MonoidAlgebra L G ≃ₐ[L] Blocks L d)) ∧
    ∃ trd : MonoidAlgebra K G →ₗ[K] K,
      (∀ (n : ℕ) (d : Fin n → ℕ), (∀ i, NeZero (d i)) →
        ∀ (e : MonoidAlgebra L G ≃ₐ[L] Blocks L d) (x : MonoidAlgebra K G),
          algebraMap K L (trd x) =
            ∑ i, Matrix.trace (e (mapRingHom G (algebraMap K L) x) i)) ∧
      ∃ ζ : MonoidAlgebra K G, IsUnit ζ ∧ (∀ x, x * ζ = ζ * x) ∧
        (∀ g : G, ζ.coeff g = trd (single g⁻¹ 1)) ∧
        (∀ a b, trd (a * b) = (a * (b * ζ)).coeff 1) ∧
        (∀ w : MonoidAlgebra K G, (∀ a b, trd (a * b) = (a * (b * w)).coeff 1) → w = ζ) := by
  sorry

end OMA.S_mo_485976_c2
