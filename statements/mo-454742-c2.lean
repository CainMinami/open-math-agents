-- corrects: mo-454742
import Mathlib

/-!
# 有限复仿射二次交的严格上界

原题 https://mathoverflow.net/questions/454742

令 Q 为至多二次的多项式空间的维数，即 (n+1)(n+2)/2。
令 r = Q-m。若一次和二次取值空间相同，则 N ≤ r。否则仿射维数至多为
r-2，可在较少变量中逐次投影消元。
当 r ≤ 4 时可得 N ≤ r。一般界不主张最优，原帖另列的几乎完全交猜想仍是独立问题。
-/

namespace OMA.S_mo_454742_c2

open MvPolynomial

def bound (s : ℕ) : ℕ :=
  if s = 0 then 1 else 2 ^ (2 ^ (s - 1))

theorem main : ∀ (n m : ℕ), n < m →
    ∀ F : Fin m → MvPolynomial (Fin n) ℂ, LinearIndependent ℂ F →
    (∀ i, (F i).totalDegree = 2) →
    ∀ Z : Set (Fin n → ℂ), Z = {x | ∀ i, eval x (F i) = 0} → Z.Finite →
    let r := (n + 2).choose 2 - m
    Z.ncard < (if r ≤ 4 then r else bound (min n (r - 2))) + 1 := by
  sorry

end OMA.S_mo_454742_c2
