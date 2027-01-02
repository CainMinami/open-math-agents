-- corrects: oeis-a059163
import Mathlib

/-!
Mathar 猜想 https://oeis.org/A059163，序号从零开始。
按 Wallgren (https://oeis.org/A059126/a059126.txt) 的 W1 交错规则，
每轮在升高一级的各项前插入 1，得到长度为 2^d 的前缀。
W2{2}* 将各项展开成以该项开头的短语。取深度 n 足以读取第 n 项。
另一侧直接按整除层数定位 W3{2,2}* 的外层元素，依次读取两层
短语中的位置，作幂替换，再按 Irvine 的公式折叠。
-/
namespace OMA.S_oeis_a059163_c2

def prefixW : ℕ → List ℕ
  | 0 => [1]
  | d + 1 => (prefixW d).flatMap fun h => [1, h + 1]

def A059129 (n : ℕ) : ℕ :=
  ((prefixW n).flatMap fun h => [h, h + 1, h])[n]?.getD 0

def A059151 (i : ℕ) : ℕ :=
  2 ^ (padicValNat 2 (i / 9 + 1) + (if i / 3 % 3 = 1 then 1 else 0)
    + (if i % 3 = 1 then 1 else 0) : ℕ)

def A059163 (n : ℕ) : ℕ :=
  A059151 (3*n) + A059151 (3*n+1) + A059151 (3*n+2)

theorem main : ∀ n : ℕ, A059163 n = 2 ^ (1 + A059129 n) := by sorry

end OMA.S_oeis_a059163_c2
