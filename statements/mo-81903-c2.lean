-- corrects: mo-81903
import Mathlib

/-!
原题 https://mathoverflow.net/questions/81903

对给定的不同素数 p、q，以任意正整数 n、r 为参数。计算 p 在模
p^n + q^r 下的乘法阶 t。若 t 是 2n 的正倍数且 p^(t/2) < q^r，
则得到唯一的三元组 (n,t/2,r)，否则该参数对无解。
-/
namespace OMA.S_mo_81903_c2

noncomputable def period (p q n r : ℕ) : ℕ :=
  orderOf (p : ZMod (p ^ n + q ^ r))

theorem main : ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q →
    ∀ n r : ℕ, 0 < n → 0 < r →
    let t := period p q n r
    {m : ℕ | 0 < m ∧ n ∣ m ∧ p ^ n + q ^ r ∣ p ^ (2 * m) - 1 ∧ p ^ m < q ^ r} =
      if 0 < t ∧ 2 * n ∣ t ∧ p ^ (t / 2) < q ^ r then {t / 2} else ∅ := by sorry

end OMA.S_mo_81903_c2
