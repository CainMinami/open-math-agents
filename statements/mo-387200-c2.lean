-- corrects: mo-387200
import Mathlib

/-!
MathOverflow 387200

LieAlgebra.Basis 指定 Cartan 子代数、正根系及单根生成元。
取负单根生成元 f 的和 N。按原题给出的正则性，N 的中心化子维数最小。
这里的内共轭由有限次幂零内导子的指数作用给出。

Y 在 X 的中心化子中的中心化子是两个伴随算子的核的交。
结论既计算其维数，也直接断言它在所有与 X 对易的元素中达到最小值。

https://mathoverflow.net/questions/387200
-/

namespace OMA.S_mo_387200_c2

open LieAlgebra Module

variable {L : Type} [LieRing L] [LieAlgebra ℂ L]

def innerStep (u v : L) : Prop :=
  letI : Module ℚ L := Module.compHom L (algebraMap ℚ ℂ)
  ∃ z : L, IsNilpotent (ad ℂ L z) ∧ IsNilpotent.exp (ad ℂ L z) u = v

theorem main : ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    [LieAlgebra.IsSimple ℂ L] (H : LieSubalgebra ℂ L) (ι : Type) [Fintype ι]
    (b : LieAlgebra.Basis ι H) (X : H),
    let N := ∑ i, b.f i
    (∀ u : L, finrank ℂ (ad ℂ L N).ker ≤ finrank ℂ (ad ℂ L u).ker) →
    ∃ Y : L, Relation.ReflTransGen innerStep (N + (X : L)) ((X : L) + Y) ∧
      (ad ℂ L (X : L)).IsSemisimple ∧ ⁅(X : L), Y⁆ = 0 ∧ IsNilpotent (ad ℂ L Y) ∧
      finrank ℂ ((ad ℂ L (X : L)).ker ⊓ (ad ℂ L Y).ker : Submodule ℂ L) =
        finrank ℂ (ad ℂ L N).ker ∧
      ∀ Z : L, ⁅(X : L), Z⁆ = 0 →
        finrank ℂ ((ad ℂ L (X : L)).ker ⊓ (ad ℂ L Y).ker : Submodule ℂ L) ≤
        finrank ℂ ((ad ℂ L (X : L)).ker ⊓ (ad ℂ L Z).ker : Submodule ℂ L) := by
  sorry

end OMA.S_mo_387200_c2
