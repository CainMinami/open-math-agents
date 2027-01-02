-- corrects: oeis-a113318
import Mathlib

/-!
# A113318　与四次方没有公共数字的互异数位根

原题 https://oeis.org/A113318 的完整性猜想是第一项等式，沿用
@darealpandaboi 的十进制解释。OEIS 引用 H. Ibstedt 对 JRM Problem 2623
的解答（2003–04）。Patrick De Geest 的 https://worldofnumbers.com/ninedig2.htm
也列出了这 26 个根。

以下两项是本版的加强结果。第二项允许根中有任意多个 0，只要求非零数字
互异，因此预先没有位数限制。第三项给出任意进制、任意正指数下的数位和界，
即使根中有重复数字也成立。对于非零数字互异的根，数位和至多为所有数字
之和，故这个界能控制第二项中的位数。三项都允许幂中有重复数字。
-/

namespace OMA.S_oeis_a113318_c2

def terms : List ℕ :=
  [2, 3, 4, 7, 8, 9, 24, 27, 28, 32, 42, 52, 53, 58, 59, 67, 89, 93, 203, 258,
   284, 324, 329, 832, 843, 2673]

theorem main :
    {m : ℕ | 0 < m ∧ (Nat.digits 10 m).Nodup ∧
      ∀ d ∈ Nat.digits 10 (m ^ 4), d ∉ Nat.digits 10 m} = {m | m ∈ terms} ∧
    {m : ℕ | 0 < m ∧ ((Nat.digits 10 m).filter (· != 0)).Nodup ∧
      ∀ d ∈ Nat.digits 10 (m ^ 4), d ∉ Nat.digits 10 m} = {m | m ∈ 8009 :: terms} ∧
    ∀ b e m : ℕ, 1 < b → 0 < e → 0 < m →
      (∀ d ∈ Nat.digits b (m ^ e), d ∉ Nat.digits b m) →
      e * Nat.log b m < (Nat.digits b m).sum ^ e := by sorry

end OMA.S_oeis_a113318_c2
