-- corrects: mo-126366
import Mathlib

/-!
原题 https://mathoverflow.net/questions/126366 问两种素性检验何时发生速度反转。
题中没有指定机器、实现、轮数或输入分布。这里按单个输入给出带时间参数的
判据，再给出一个具体的交叉区间，并检验能否只按输入大小切换算法。

比较通过共同的偶数检查后的奇数 n ≥ 5。两种程序都返回判定和工作量。
试除逐个尝试 3,5,7,… 直到超过平方根或找到因子。Miller–Rabin 使用
预先选好的合法底数，整批执行，不在发现证据后中断。时间按试除一步、
每轮准备和每个二进制位的耗时分别计价，参数可按机器和操作数长度选取。
具体数值采用模约简次数，忽略其余开销，不能当作硬件实测时间。
-/

namespace OMA.S_mo_126366_c2

/-- 从第 i 个奇候选数开始，至多再试 m 次，计入找到因子的那次试除。 -/
def trialLoop (n i : ℕ) : ℕ → Bool × ℕ
  | 0 => (true, 0)
  | m + 1 =>
    if n % (2 * i + 3) = 0 then (false, 1)
    else
      let r := trialLoop n (i + 1) m
      (r.1, r.2 + 1)

def trial (n : ℕ) : Bool × ℕ :=
  trialLoop n 0 ((Nat.sqrt n - 1) / 2)

/-- 二进制幂梯。对指数前缀 e 保存相邻两幂 a^e, a^(e+1) 的余数、
强检验标志及已处理位数。每位做两次模乘。奇前缀重置标志，偶前缀
延续平方链。因此在 e = (n-1)/2 且 n-1 = 2^s d（d 奇）时，
最后一次重置检验 a^d = ±1，之后依次检查直到 a^(2^(s-1)d) 的 −1。 -/
def ladder (n a e : ℕ) : (ℕ × ℕ × Bool) × ℕ :=
  if e = 0 then ((1, a, false), 0)
  else
    let r := ladder n a (e / 2)
    let x := r.1.1
    let y := r.1.2.1
    let xy := x * y % n
    if e % 2 = 1 then
      ((xy, y * y % n, decide (xy = 1 ∨ xy = n - 1)), r.2 + 1)
    else
      let xx := x * x % n
      ((xx, xy, r.1.2.2 || decide (xx = n - 1)), r.2 + 1)
termination_by e
decreasing_by omega

/-- 底数索引 0,…,n-4 对应底数 2,…,n-2，允许有放回抽样。 -/
def millerRabin (n : ℕ) : List (Fin (n - 3)) → Bool × ℕ
  | [] => (true, 0)
  | a :: rest =>
    let r := ladder n (a.val + 2) (n / 2)
    let t := millerRabin n rest
    (r.1.2.2 && t.1, r.2 + t.2)

def mrTime (n : ℕ) (bases : List (Fin (n - 3))) (setup bit : ℕ) : ℕ :=
  setup * bases.length + bit * (millerRabin n bases).2

/-- 与一批强检验等时或更快的完整试除步数。 -/
def budget (n rounds setup bit divTime : ℕ) : ℕ :=
  (setup * rounds + bit * (rounds * Nat.log 2 n)) / divTime

/-- 前 k 个奇候选数都没有使试除提前结束。 -/
def survives (n k : ℕ) : Prop :=
  ∀ i : ℕ, i < k → ¬ (2 * i + 3) ∣ n

/-- 一般时间判据。具体取 16 轮、每位两次模约简、每次试除一次模约简时，
小于 1281² 的输入试除严格更快。对素数，从 1281² 到 1283² 之前
两者打平，从 1283² 起强检验严格更快。对任意固定的正轮数和正的单步耗时，
在任意给定界限以上都有一对相距至多 4 的奇数，较小的素数适合强检验，
较大的 3 的倍数适合试除，因而不存在对所有大输入都有效的切换点。 -/
theorem main :
    (∀ n : ℕ, 5 ≤ n → Odd n → ∀ bases : List (Fin (n - 3)), bases ≠ [] →
      ∀ setup bit divTime : ℕ, 0 < bit → 0 < divTime →
        (mrTime n bases setup bit < divTime * (trial n).2 ↔
          (2 * budget n bases.length setup bit divTime + 3) ^ 2 ≤ n ∧
          survives n (budget n bases.length setup bit divTime))) ∧
    (∀ n : ℕ, 5 ≤ n → Odd n → ∀ bases : List (Fin (n - 3)), bases.length = 16 →
      (n < 1640961 → (trial n).2 < mrTime n bases 0 2) ∧
      (mrTime n bases 0 2 < (trial n).2 ↔
        1646089 ≤ n ∧ survives n (32 * Nat.log 2 n)) ∧
      (n.Prime →
        ((trial n).2 < mrTime n bases 0 2 ↔ n < 1640961) ∧
        ((trial n).2 = mrTime n bases 0 2 ↔ 1640961 ≤ n ∧ n < 1646089) ∧
        (mrTime n bases 0 2 < (trial n).2 ↔ 1646089 ≤ n))) ∧
    (∀ rounds setup bit divTime : ℕ, 0 < rounds → 0 < bit → 0 < divTime →
      ∀ bound : ℕ, ∃ p n : ℕ,
        bound ≤ p ∧ 5 ≤ p ∧ p < n ∧ n ≤ p + 4 ∧ Odd p ∧ p.Prime ∧ Odd n ∧ 3 ∣ n ∧
        (∀ bases : List (Fin (p - 3)), bases.length = rounds →
          mrTime p bases setup bit < divTime * (trial p).2) ∧
        (∀ bases : List (Fin (n - 3)), bases.length = rounds →
          divTime * (trial n).2 < mrTime n bases setup bit)) := by sorry

end OMA.S_mo_126366_c2
