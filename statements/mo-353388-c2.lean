-- corrects: mo-353388
import Mathlib

/-!
Adam Bailey 在 https://mathoverflow.net/questions/353388 的回答给出了
后两项为孪生素数的参数族。这里同时证明逆向刻画并验证四组实例。
-/

namespace OMA.S_mo_353388_c2

def TwinSolution (p q r : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ r.Prime ∧ r = q + 2 ∧ 3*p^2 + q^2 = r^2 + 3

theorem main :
    (∀ p q r : ℕ, TwinSolution p q r ↔
      ∃ m : ℕ, 0 < m ∧ p = 2*m + 1 ∧ q = 3*m*(m+1) - 1 ∧
        r = 3*m*(m+1) + 1 ∧ (2*m + 1).Prime ∧
        (3*m*(m+1) - 1).Prime ∧ (3*m*(m+1) + 1).Prime) ∧
    TwinSolution 3 5 7 ∧ TwinSolution 5 17 19 ∧
    TwinSolution 19 269 271 ∧ TwinSolution 61 2789 2791 := by sorry

end OMA.S_mo_353388_c2
