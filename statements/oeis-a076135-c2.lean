-- corrects: oeis-a076135
import Mathlib

/-!
# OEIS A076135 与 Pólya 猜想

https://oeis.org/A076135 的评论和程序中，O 计奇数个素因子的项，E 计偶数个素因子的项，
与标题中的顺序相反。素因子按重数计。每个 k 对 L(n) = E(n) − O(n) 的贡献为
(-1)^Ω(k)，求和从 1 开始，考察最小值时按 Pólya 的约定限制 n ≥ 2。

这里否定原条目关于 906180359 的最小性断言，并比较 Tanaka 和 Lehman 的两个端点。
Tanaka (1980) 还确定了真正的最小值为 906150257。此处不声称已验证其之前的全部前缀。
参见 https://doi.org/10.3836/tjm/1270216093 及 https://arxiv.org/abs/1112.4911 第 1 节。
-/

namespace OMA.S_oeis_a076135_c2

def O (n : ℕ) : ℕ :=
  ((Finset.Ioc 0 n).filter fun k => k.primeFactorsList.length % 2 = 1).card

def E (n : ℕ) : ℕ :=
  ((Finset.Ioc 0 n).filter fun k => k.primeFactorsList.length % 2 = 0).card

theorem main :
    (E 906150257 : ℤ) - O 906150257 = (E 906180359 : ℤ) - O 906180359 ∧
    ¬ IsLeast {n : ℕ | 2 ≤ n ∧ O n + 1 = E n} 906180359 := by sorry

end OMA.S_oeis_a076135_c2
