-- corrects: mo-280515
import Mathlib

/-!
# 通用三次型能否像 Ramanujan 的四元二次型那样列成有限表？

原题 https://mathoverflow.net/questions/280515

Ramanujan 的分类列出所有通用的正整系数四元对角二次型，忽略变量的排列。
这里否定相应的有限列表分类。对每个固定的变量数 n + 4，任给一张有限表，
总有一个正整系数对角三次型表示每个整数，且在任意整可逆线性换元下
都与表中各项不同。表中允许任意函数，因而也包括有混合项的三次型。
n = 0 就是四元情形。此结论不排除用无限参数族或其他判据分类。
-/

namespace OMA.S_mo_280515_c2

def cubic {r : ℕ} (a x : Fin r → ℤ) : ℤ :=
  ∑ i, a i * (x i) ^ 3

theorem main :
    ∀ (n : ℕ) (s : Finset ((Fin (n + 4) → ℤ) → ℤ)),
      ∃ a : Fin (n + 4) → ℤ, (∀ i, 0 < a i) ∧ Function.Surjective (cubic a) ∧
        ∀ f ∈ s, ∀ e : (Fin (n + 4) → ℤ) ≃ₗ[ℤ] (Fin (n + 4) → ℤ),
          ¬ ∀ x, cubic a x = f (e x) := by sorry

end OMA.S_mo_280515_c2
