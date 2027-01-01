-- corrects: mo-378422
import Mathlib

/-!
原题见 https://mathoverflow.net/questions/378422 。
在含幺复 C*-代数中，非平凡投影指 0 和 1 以外的自伴幂等元。
紧致性和连通性均取范数拓扑。若此存在命题为假，则附加中心平凡
或代数为单的条件也无法得到例子。
-/

namespace OMA.S_mo_378422_c2

theorem main :
    ∃ (A : Type) (alg : CStarAlgebra A),
      letI : CStarAlgebra A := alg
      let P : Set A := {p | IsStarProjection p ∧ p ≠ 0 ∧ p ≠ 1}
      (¬ Nonempty (A ≃⋆ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)) ∧
        P.Nonempty ∧ IsCompact P ∧ IsConnected P := by sorry

end OMA.S_mo_378422_c2
