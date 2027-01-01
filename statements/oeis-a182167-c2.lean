-- corrects: oeis-a182167
import Mathlib

/-!
# A182167 的累计频次排名

Alex Ratushnyak 在 https://oeis.org/A182167 列出 0, 1, 2, 3, 5, 8, ...，
猜想最常出现的值恰为 Fibonacci 数。原文明确列入 0，未规定各值的名次或截断点。

这里将“最常出现”解释为在任意长的前缀中仍能进入某个固定的前列范围。
具体说，给定 k，存在只依赖于 k 的有限界 R，使得有任意大的 N 满足
前 N 项中严格比 k 出现得更多的值至多有 R 个。并列者同名次，无需名次稳定。
比较在同一 N 处进行，即使各值的自然密度全为零，也能区分累计次数。

Rank convention for A182167. A value qualifies if it attains a bounded rank
along arbitrarily long prefixes. Ties share a rank. The bound can depend on
the value. The conjectured set equality includes zero and imposes no ordering.
-/

namespace OMA.S_oeis_a182167_c2

def a (n : ℕ) : ℕ :=
  min (Nat.fib n % n) (n - Nat.fib n % n)

def freq (k N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter (fun n => a n = k)).card

/-- 前 N 项中比 k 出现得更多的不同取值数。所有出现过的值都在 [0,N] 内。 -/
def ahead (k N : ℕ) : ℕ :=
  ((Finset.range (N + 1)).filter (fun m => freq k N < freq m N)).card

def amongMostFrequent (k : ℕ) : Prop :=
  ∃ R : ℕ, ∀ M : ℕ, ∃ N ≥ M, ahead k N ≤ R

theorem main :
    ∀ k : ℕ, amongMostFrequent k ↔ ∃ i : ℕ, k = Nat.fib i := by
  sorry

end OMA.S_oeis_a182167_c2
