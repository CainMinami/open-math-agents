-- corrects: mo-409036
import Mathlib

/-!
# 有限阿贝尔群中总和为零的有序子集三元组

三个子集独立选取，允许相同。右端只需角色阶的分布，每个阶整除 k 的角色
贡献一个带符号二项式的立方。等式两侧已乘以群阶以消去分母。
原题 https://mathoverflow.net/questions/409036
-/

namespace OMA.S_mo_409036_c2

open Finset

def count (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (k : ℕ) : ℕ :=
  let s := powersetCard k (univ : Finset G)
  ((s ×ˢ s ×ˢ s).filter fun p =>
    (∑ x ∈ p.1, x) + (∑ x ∈ p.2.1, x) + (∑ x ∈ p.2.2, x) = 0).card

def weight (n k d : ℕ) : ℤ :=
  if d ∣ k then (-1 : ℤ) ^ (k + k / d) * (n / d).choose (k / d) else 0

theorem main :
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (k : ℕ),
      (Fintype.card G : ℤ) * count G k =
        ∑ χ : AddChar G ℂ, (weight (Fintype.card G) k (addOrderOf χ)) ^ 3 := by
  sorry

end OMA.S_mo_409036_c2
