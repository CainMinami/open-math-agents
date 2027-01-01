-- corrects: oeis-a218543
import Mathlib

/-!
# A218543 的两个比值为何随层数平缓变化

原题见 https://oeis.org/A218543 。记 O、E、T 分别为 A218543、A218542、A213709。
每次从 2^(n+1)−1 出发，减去当前数的二进制位和，直到首次到达 2^n−1。
`walkCounts` 将分块算法与逐步定义联系起来。本文用 O/T 和 O/E 的相邻差
刻画原图的平滑程度。O/E 从 n = 2 开始有意义。

两个差的共同分子 D 是下一层的奇偶计数相对于本层的偏差。
对任意 n = m + r + 1，把本层分成 2^r 个宽为 2^(m+1) 的区间。
同一高位权重的区间有相同的局部行走规则。每次二分时，一半的高位权重增加 1，
另一半不变，于是相同规则的出现次数是二项式系数。入块位置可能不同，
`spread` 取所有允许偏移的最大误差，不需要假设各块独立。

定理的第三项等价于 |D| ≤ errorBound + √(variance / (r+1))。
其中 1/√(r+1) 来自二项式平均对一阶差分的抑制。第四项给出原表到 n = 47
的具体变化界。自 n = 20 起，证明取 m = 18，用第三项推出这些界。
原条目把有限侧枝的分布列为一种可能的解释。这里给出直接来自二进制递归的机制，
未假设侧枝的统计规律，也未断言两个比值的极限。
-/

namespace OMA.S_oeis_a218543_c2

/-- 从奇数 2p+1 向下处理一对数。k 是正整数 p 的二进制位和。 -/
def pairStep (k : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (k - 1, 1, 0)
  | 1 => (k - 1, 0, 1)
  | i + 2 => (i, 0, 0)

/-- 先对入块偏移量求值，再处理子区间。 -/
def enter (f : ℕ → ℕ × ℕ × ℕ) (i : ℕ) : ℕ × ℕ × ℕ :=
  match i with
  | 0 => f 0
  | j + 1 => f (j + 1)

/-- 宽为 2^(m+1) 的块，高位权重为 k，从块顶向下偏移 i 个整数进入。
依次返回越过块底后的偏移、奇数出发次数、偶数出发次数。 -/
def block : ℕ → ℕ → ℕ → ℕ × ℕ × ℕ
  | 0 => pairStep
  | m + 1 => fun k i =>
    let u := block m (k + 1) i
    let v := enter (block m k) u.1
    (v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)

def odds (n : ℕ) := if n = 0 then 0 else (block (n-1) 1 0).2.1
def evens (n : ℕ) := if n = 0 then 1 else (block (n-1) 1 0).2.2
def total (n : ℕ) := odds n + evens n

def step (x : ℕ) := x - (Nat.digits 2 x).sum
def top (n : ℕ) := 2 ^ n - 1

/-- 按每一步的落点计数，不含起点，含终点。总步数减奇数次数即为偶数次数。 -/
def walkCounts (n : ℕ) : Prop :=
  let x := top (n + 1)
  let t := total n
  step^[t] x = top n ∧
  (∀ j < t, 2 ^ n ≤ step^[j] x) ∧
  (∑ j ∈ Finset.range t, step^[j+1] x % 2) = odds n

def share (n : ℕ) : ℚ := (odds n : ℚ) / total n
def ratio (n : ℕ) : ℚ := (odds n : ℚ) / evens n

/-- 两个比值一阶差分的共同分子。 -/
def change (n : ℕ) : ℤ :=
  (odds (n+1) : ℤ) * evens n - (odds n : ℤ) * evens (n+1)

/-- 未归一化的二项式平均。mix r f k 是 f(k+j) 按二项式系数 C(r,j) 加权的和。 -/
def mix : ℕ → (ℕ → ℤ) → ℕ → ℤ
  | 0 => fun f k => f k
  | r+1 => fun f k => mix r f k + mix r f (k+1)

/-- 以第 n 层的奇偶计数为基准，度量块内奇偶计数的带符号偏差。 -/
def score (n m k i : ℕ) : ℤ :=
  ((block m k i).2.1 : ℤ) * evens n - (odds n : ℤ) * (block m k i).2.2

def profile (n m k : ℕ) := score n m k 0

/-- 入块位置与块顶不同时，局部偏差变化的上界。 -/
def spread (n m k : ℕ) : ℤ :=
  ↑((Finset.range (k + m + 2)).sup fun i => (score n m k i - profile n m k).natAbs)

/-- 下一层的误差加上本层误差的两倍，对应两层的块数之比。 -/
def errorBound (m r : ℕ) : ℤ :=
  let v := spread (m+r+1) m
  mix (r+1) v 1 + 2 * mix r v 1

/-- 取 J 服从 Binomial(r+1, 1/2)。为使计算保持整值，将 profile n m (1+J)
的方差乘以 4^(r+1)。 -/
def variance (m r : ℕ) : ℤ :=
  let f := profile (m+r+1) m
  2^(r+1) * mix (r+1) (fun k => f k ^ 2) 1 - (mix (r+1) f 1)^2

/-- 原图各段的一阶差分上界分别为 1/(4p) 和 1/p，p 取下列值。 -/
def precisionAt (n : ℕ) : ℕ :=
  if n < 7 then 1 else if n < 10 then 6 else if n < 15 then 16 else
  if n < 20 then 20 else if n < 30 then 32 else if n < 36 then 60 else 100

theorem main :
    (∀ n, walkCounts n) ∧
    (∀ n, 2 ≤ n → 0 < evens n ∧
      share (n+1) - share n = (change n : ℚ) / (total (n+1) * (total n : ℚ)) ∧
      ratio (n+1) - ratio n = (change n : ℚ) / (evens (n+1) * (evens n : ℚ))) ∧
    (∀ m r : ℕ, ((r : ℤ) + 1) *
      (max 0 (|change (m+r+1)| - errorBound m r))^2 ≤ variance m r) ∧
    (∀ n : ℕ, 2 ≤ n → n < 47 →
      |share (n+1) - share n| ≤ 1 / (4 * (precisionAt n : ℚ)) ∧
      |ratio (n+1) - ratio n| ≤ 1 / (precisionAt n : ℚ)) := by sorry

end OMA.S_oeis_a218543_c2
