-- corrects: mo-510456
import Mathlib

/-!
# MathOverflow 510456

原题 https://mathoverflow.net/questions/510456 询问所有 2 ≤ n < m 的统一闭式。
这里给出一个整数闭式，允许整除、幂、按位与和下取整对数。展开下列定义后，
运算次数与 n、m 无关。中间整数极大，本式主要用于回答存在性问题。

geo 和 ramp 分别编码全 1 和从 0 开始的等差数列。各层从高到低的坐标为
截止下标 k、数字 d、乘数 i+1、前缀的高位 t 及数位 j。每格最高位作比较标记。
目标数字出现的条件是正前缀 tn+d 对应的区间含有该倍数，故不会计入前导零。
按块检测零值，先标记缺失的数字，再标记已覆盖全部数字的截止下标。
最后取补并读出最高非零块的下标，得到最后一个尚未覆盖全部数字的 k。
-/

namespace OMA.S_mo_510456_c2

def geo (b l : ℕ) : ℕ := (b ^ l - 1) / (b - 1)

def ramp (b l : ℕ) : ℕ := (l * b ^ l - b * geo b l) / (b - 1)

def geMask (s x y : ℕ) : ℕ := (s + x - y) &&& s

def hits (n m K X H C D V Z : ℕ) : ℕ :=
  let B := 2 * H
  let r := geo Z K
  let a := geo V n
  let u := geo D K
  let v := geo C X
  let w := geo B X
  let p := geo (n * B) X
  let e := r * a * u * v * w
  let s := e * H
  let cutoff := ramp Z K * a * u * v * w
  let mult := r * a * ramp D K * v * w + e
  let lo := r * a * u * ramp C X * p * n + r * ramp V n * u * v * p
  let width := r * a * u * v * p
  geMask s cutoff mult &&& geMask s lo e &&&
    geMask s (mult * m) lo &&& geMask s (lo + width) (mult * m + e)

def formula (n m : ℕ) : ℕ :=
  let K := n ^ 2
  let X := K * m + 1
  let H := 2 ^ ((X * n + n) * n ^ X + X + K + 1)
  let C := (2 * H) ^ X
  let D := C ^ X
  let U := D ^ K
  let V := 2 * U
  let W := V ^ n
  let Z := 2 * W
  let missing := geMask (geo Z K * geo V n * U) 0 (hits n m K X H C D V Z)
  let top := geo Z K * W
  Nat.log Z (top - geMask top 0 missing) + 1

/-- k 是使前 k 个正倍数合起来覆盖所有数字的最小下标，即各首次出现下标的最大值。 -/
def IsCoverTime (n m k : ℕ) : Prop :=
  IsLeast {r : ℕ | ∀ d < n, ∃ i : ℕ, 0 < i ∧ i ≤ r ∧ d ∈ Nat.digits n (i * m)} k

theorem main : ∀ n m : ℕ, 2 ≤ n → n < m → IsCoverTime n m (formula n m) := by
  sorry

end OMA.S_mo_510456_c2
