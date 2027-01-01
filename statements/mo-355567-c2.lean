-- corrects: mo-355567
import Mathlib

/-!
# 单位球面的等距是否决定 Banach 空间的等距类型

原题 https://mathoverflow.net/questions/355567
复 Banach 空间也可限制标量到实数，所涉及的距离和球面均不变。
-/

namespace OMA.S_mo_355567_c2

abbrev Sphere (X : Type) [Norm X] := {x : X // ‖x‖ = 1}

theorem main :
    ∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      (f : Sphere X → Sphere Y), Isometry f → Function.Surjective f →
      ∃ F : X → Y, Isometry F ∧ Function.Surjective F := by sorry

end OMA.S_mo_355567_c2
