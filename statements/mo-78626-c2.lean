-- corrects: mo-78626
import Mathlib

/-!
# Small primes attract large primes

原题 https://mathoverflow.net/questions/78626 询问是否已有定量结果，没有指定概率模型。
这里给出确定性的计数答案。参见 P. Erdős, *Problems and results on consecutive
integers* (1976), Theorem 1 的证明，特别是式 (20) 前的素因子分组
https://doi.org/10.5486/PMD.1976.23.3-4.15
以及 *A Theorem of Sylvester and Schur* (1934), p. 283 的素数幂引理。
下述相邻区间的修正项是由该方法推导的，原文没有直接陈述这个版本。

令 I = [a,b] 为观察到小素因子聚集的区间，J = [n-k+1,n] 为左侧或右侧的相邻区间。
小素数为 p ≤ y。基准下界是 ⌈logₙ (n choose k)⌉ − π(y)，计数 J 中有大素因子的整数。
若 I 内 p 的一个倍数到 J 两端的距离都小于 p，则下界增加 1。只知道 I 内出现的
小素数总数时，至多扣除 π(k+b−a) 个。若 y ≥ k，所保证的大素因子还可取为互异。
例如 I = [1100,1106]、y = 29 时，左右各取六个邻数，每侧均有六个符合距离条件的
小素数，第一条下界在每侧各保证至少两个带有大素因子的整数。
-/

namespace OMA.S_mo_78626_c2

open Finset

def smallHits (a b y : ℕ) : Finset ℕ :=
  (Nat.primesLE y).filter fun p => ∃ x ∈ Icc a b, p ∣ x

def closeHits (a b n k y : ℕ) : Finset ℕ :=
  (Nat.primesLE y).filter fun p =>
    ∃ x ∈ Icc a b, p ∣ x ∧ n < x + p ∧ x < n - k + 1 + p

/-- 用偏移 i 表示相邻区间中的整数 n − i。 -/
def largeOffsets (n k y : ℕ) : Finset ℕ :=
  (range k).filter fun i => ∃ p ∈ (n - i).primeFactors, y < p

theorem main :
    ∀ a b n k y : ℕ, 0 < a → a ≤ b → 0 < k → k ≤ n →
      (b = n - k ∨ a = n + 1) →
      Nat.clog n (n.choose k) + (closeHits a b n k y).card ≤
        (Nat.primesLE y).card + (largeOffsets n k y).card ∧
      Nat.clog n (n.choose k) + (smallHits a b y).card ≤
        (Nat.primesLE y).card + (largeOffsets n k y).card + (Nat.primesLE (k + b - a)).card ∧
      (k ≤ y → ∃ f : ℕ → ℕ, Set.InjOn f ↑(largeOffsets n k y) ∧
        ∀ i ∈ largeOffsets n k y, (f i).Prime ∧ y < f i ∧ f i ∣ n - i) := by
  sorry

end OMA.S_mo_78626_c2
