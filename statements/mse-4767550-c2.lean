-- corrects: mse-4767550
import Mathlib

/-!
[原题](https://math.stackexchange.com/questions/4767550) 询问两个推广是否有反例。
原文允许任意素数，未出现的素数使两式均为零。这里研究有实质内容的版本，
只考虑整除某个成员的素数，并要求集合含有大于一的数，保证有候选素数。
两个不等式均以正分母交叉相乘。问是否存在同一个集合使两个推广都失败。
-/

namespace OMA.S_mse_4767550_c2

def IsLcmClosed (M : Finset ℕ) : Prop :=
  M.Nonempty ∧ (∀ m ∈ M, 0 < m) ∧ ∀ a ∈ M, ∀ b ∈ M, Nat.lcm a b ∈ M

def nu (p : ℕ) (M : Finset ℕ) : ℕ := M.sup (padicValNat p)

theorem main :
    ∃ M : Finset ℕ, IsLcmClosed M ∧ (∃ m ∈ M, 1 < m) ∧
      ∀ p : ℕ, p.Prime → (∃ m ∈ M, p ∣ m) →
        (1 + nu p M) * (M.filter (fun m => p ∣ m)).card < nu p M * M.card ∧
        2 * (∑ m ∈ M, padicValNat p m) < nu p M * M.card := by sorry

end OMA.S_mse_4767550_c2
