-- corrects: oeis-a096126
import Mathlib

/-!
# OEIS A096126 / A096127 联合订正：最小整数商与最大指数

Amarnath Murthy 的 https://oeis.org/A096126 和 https://oeis.org/A096127
提出同一个猜想。按社区复核意见，两条合计一项，本订正不另计成果。
A096126 原陈述及证明见 @agchua 的工作（PR #17316）。A096127 的陈述由
@garrytaulu 给出，证明见 @ecirak42 的 PR #9260。更早的双向结论见 the-omega-institute/trureturing
的 factorial_square_exact_divisibility_iff_prime_power（165f015）。

这里从 A096126 的实际整数商出发。先处理其首项，再对每个精确的商证明取最小值
等价于指数取 A096127 的最大值。因而指数 n+1 对应的商最小当且仅当 n 是素数幂，
包含两条注释所问的必要性。最后一项加强了 https://oeis.org/A057599 的互素性质，
逐一判定不超过 n 的素数是否整除该商。n = 1 时每个指数均可取，故最大指数
只在 n ≥ 2 时讨论。
-/

namespace OMA.S_oeis_a096126_c2

/-- A096126 所取最小值的集合。用乘法等式排除非整除时的截断商。 -/
def quotients (n : ℕ) : Set ℕ :=
  {q | ∃ k : ℕ, n.factorial ^ k * q = (n ^ 2).factorial}

/-- A096127 所取最大值的集合。 -/
def exponents (n : ℕ) : Set ℕ :=
  {k | n.factorial ^ k ∣ (n ^ 2).factorial}

/-- A057599。主定理先证明这个商是精确的。 -/
def partitions (n : ℕ) : ℕ :=
  (n ^ 2).factorial / n.factorial ^ (n + 1)

theorem main :
    quotients 1 = {1} ∧
    ∀ n : ℕ, 2 ≤ n →
      n.factorial ^ (n + 1) * partitions n = (n ^ 2).factorial ∧
      (∃ q, IsLeast (quotients n) q) ∧
      (∀ k q : ℕ, n.factorial ^ k * q = (n ^ 2).factorial →
        (IsLeast (quotients n) q ↔ IsGreatest (exponents n) k)) ∧
      (IsLeast (quotients n) (partitions n) ↔ IsPrimePow n) ∧
      (∀ p : ℕ, p.Prime → p ≤ n →
        (¬ p ∣ partitions n ↔ ∃ e : ℕ, 0 < e ∧ p ^ e = n)) := by
  sorry

end OMA.S_oeis_a096126_c2
