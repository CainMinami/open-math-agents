-- corrects: mo-56914
import Mathlib

/-!
An inverse problem for altitudes, answering the request for other important lines
in https://mathoverflow.net/questions/56914. We place A = (0,0), B = (t,0),
C = (u,z). The doubled area is t*z. Each altitude is the distance to the
opposite supporting line, given by doubled area divided by opposite side length.
This includes obtuse triangles, where a perpendicular foot may be external.
-/

namespace OMA.S_mo_56914_c2

theorem main : ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z →
    1 / x < 1 / y + 1 / z → 1 / y < 1 / x + 1 / z → 1 / z < 1 / x + 1 / y →
    ∃ t u : ℝ, 0 < t ∧ 0 < t * z ∧
      t * z / Real.sqrt ((u - t)^2 + z^2) = x ∧
      t * z / Real.sqrt (u^2 + z^2) = y ∧
      t * z / t = z := by sorry

end OMA.S_mo_56914_c2
