-- corrects: mo-400809
import Mathlib

/-!
原题 https://mathoverflow.net/questions/400809
平面采用实坐标。边向量 (u,v) 非零，逆时针旋转直角得到另一条边
(-v,u)。可从任意顶点开始逆时针编号，因此可把 B 外的顶点放在首位。
原题没有要求凸集有非空内部，也没有要求差集的边界是 Jordan 曲线。
-/

namespace OMA.S_mo_400809_c2

open Set

theorem main :
    ∃ A B : Set (ℝ × ℝ), Convex ℝ A ∧ IsCompact A ∧ Convex ℝ B ∧ IsCompact B ∧
      let C := A \ B
      C.Nonempty ∧ SimplyConnectedSpace ↥C ∧
      ¬ ∃ x y u v : ℝ, (u, v) ≠ (0, 0) ∧
        (x, y) ∈ frontier C \ B ∧
        (x + u, y + v) ∈ frontier C ∧
        (x + u - v, y + v + u) ∈ frontier C ∧
        (x - v, y + u) ∈ frontier C := by sorry

end OMA.S_mo_400809_c2
