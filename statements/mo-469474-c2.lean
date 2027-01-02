-- corrects: mo-469474
import Mathlib

/-!
# Zagier 对合与四平方表示数的奇偶性
https://mathoverflow.net/questions/469474

这里回答原帖最后的具体问题。对每个模 16 余 7 的素数，证明两个对合
的不动点集均有奇数个元素。S₂ 枚举最后一项为偶数 2w 的有序正整数
四平方表示，所得奇偶性与 Jacobi 公式一致。证明不预设该公式。
在 S 上，原帖分段定义排除的两个等号情形都不可能发生。
-/

namespace OMA.S_mo_469474_c2

abbrev Wind := ℤ × ℤ × ℤ × ℤ × ℤ

def sigma : Wind → Wind
  | (a,b,x,y,z) =>
    if x < y - z then (b,a,x+2*z,z,y-x-z)
    else if x < 2*y then (b,a,2*y-x,y,x-y+z)
    else (b,a,x-2*y,x-y+z,y)

def mu : Wind → Wind
  | (a,b,x,y,z) => (a,b,x,z,y)

theorem main : ∀ p : ℕ, p.Prime → p % 16 = 7 →
    ∃ (S : Finset Wind) (S₁ : Finset (ℤ × ℤ × ℤ)) (S₂ : Finset (ℤ × ℤ × ℤ × ℤ)),
      (∀ a b x y z, (a,b,x,y,z) ∈ S ↔
        0 < a ∧ 0 < b ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ a^2+b^2+x^2+4*y*z = (p : ℤ)) ∧
      (∀ a y z, (a,y,z) ∈ S₁ ↔
        0 < a ∧ 0 < y ∧ 0 < z ∧ 2*a^2+y*(y+4*z) = (p : ℤ)) ∧
      (∀ a b x w, (a,b,x,w) ∈ S₂ ↔
        0 < a ∧ 0 < b ∧ 0 < x ∧ 0 < w ∧ a^2+b^2+x^2+4*w^2 = (p : ℤ)) ∧
      (∀ t ∈ S, sigma t ∈ S ∧ sigma (sigma t) = t ∧ mu t ∈ S ∧ mu (mu t) = t) ∧
      (∀ t, (t ∈ S ∧ sigma t = t) ↔ ∃ a y z, (a,y,z) ∈ S₁ ∧ t = (a,a,y,y,z)) ∧
      (∀ t, (t ∈ S ∧ mu t = t) ↔ ∃ a b x w, (a,b,x,w) ∈ S₂ ∧ t = (a,b,x,w,w)) ∧
      Odd S₁.card ∧ Odd S₂.card := by sorry

end OMA.S_mo_469474_c2
