-- corrects: oeis-a348358
import Mathlib

/-!
# OEIS A348358 的变进制猜想与可行进制的计数

来源 https://oeis.org/A348358 （M. Farrokhi D. G.）
沿用 @avivorly 在父题中对数字分块的定义。

原猜想是第一项等价式从左到右的方向。评审指出取 b = (p - 3) / 2
即得见证。本版进一步证明界限是准确的，并研究可行进制的数目。
当 3b > p 时，所有可行进制恰好由小于 p / 3 的奇素数 q 通过
b = (p - q) / 2 一一给出。于是对任意 k，每个充分大的素数
都有至少 k 个不同的可行进制。逆向、双射与增长结论是本版的加强。

Nat.digits 和 Nat.ofDigits 都按低位在前的顺序处理。块内允许前导零，
例如十进制的 307 可拆为 3 和 07。每块的值严格小于 p，故不能仅有一块。
-/

namespace OMA.S_oeis_a348358_c2

def IsConcatOfSmallerPrimes (b p : ℕ) : Prop :=
  ∃ L : List (List ℕ), L.flatten = Nat.digits b p ∧
    ∀ B ∈ L, B ≠ [] ∧ (Nat.ofDigits b B).Prime ∧ Nat.ofDigits b B < p

theorem main :
    (∀ p : ℕ, p.Prime →
      (7 < p ↔ ∃ b : ℕ, 2 ≤ b ∧ IsConcatOfSmallerPrimes b p)) ∧
    (∀ p : ℕ, p.Prime →
      Set.BijOn (fun q : ℕ => (p - q) / 2)
        {q : ℕ | q.Prime ∧ 2 < q ∧ 3 * q < p}
        {b : ℕ | 2 ≤ b ∧ IsConcatOfSmallerPrimes b p ∧ p < 3 * b}) ∧
    (∀ k : ℕ, ∃ N : ℕ, ∀ p : ℕ, N ≤ p → p.Prime →
      ∃ S : Finset ℕ, S.card = k ∧ ∀ b ∈ S, 2 ≤ b ∧ IsConcatOfSmallerPrimes b p) := by
  sorry

end OMA.S_oeis_a348358_c2
