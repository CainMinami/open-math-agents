-- corrects: oeis-a068130
import Mathlib

/-!
OEIS A068130 第三条猜想的修正版。排除 0 和 1，保留所有从 3 开始的三角数。
https://oeis.org/A068130
-/

namespace OMA.S_oeis_a068130_c2

def IsTriangular (t : ℕ) : Prop :=
  ∃ m : ℕ, t = m * (m + 1) / 2

def digitSum (n : ℕ) : ℕ := (Nat.digits 10 n).sum

theorem main :
    ∀ T : ℕ, 1 < T → IsTriangular T →
      {k : ℕ | IsTriangular k ∧ digitSum k = T}.Infinite := by sorry

end OMA.S_oeis_a068130_c2
