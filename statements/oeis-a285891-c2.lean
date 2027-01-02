-- corrects: oeis-a285891
import Mathlib

/-!
# A285891 的连续正整数分拆与整行计数

https://oeis.org/A285891 （Omar E. Pol）
逐项结论保留原猜想，并计数所有满足条件的 Mathlib 整数分拆。
整行结论取自同一条目的 A001227 和 A245579 交叉引用。
按 https://oeis.org/A237048 的奇因子对应，奇因子 d 所在的列是
d 和 2n/d 中较小的那个。这给出了正项数与行和的统一解释。
-/

namespace OMA.S_oeis_a285891_c2

/-- 第 k 列开始的行号。 -/
def triangular (k : ℕ) : ℕ := k * (k + 1) / 2

/-- 不规则三角形第 n 行的全部列号，包括零项。 -/
def columns (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun k => triangular k ≤ n

/-- 第 k 列从三角数开始，每隔 k 行出现一个 1。 -/
def A237048 (n k : ℕ) : ℕ :=
  if triangular k ≤ n ∧ k ∣ n - triangular k then 1 else 0

def T (n k : ℕ) : ℕ := n * A237048 n k

open scoped Classical in
/-- 在 n 的所有分拆中选出部件恰为 m+1 至 m+k 各一次的分拆。 -/
noncomputable def consecutive (n k : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter fun p => ∃ m : ℕ, p.parts = (Finset.Ioc m (m + k)).val

def oddDivisors (n : ℕ) : Finset ℕ :=
  n.divisors.filter fun d => d % 2 = 1

def positiveColumns (n : ℕ) : Finset ℕ :=
  (columns n).filter fun k => 0 < T n k

theorem main : ∀ n : ℕ, 0 < n →
    (∀ k ∈ columns n,
      (consecutive n k).card = A237048 n k ∧
      T n k = ∑ p ∈ consecutive n k, p.parts.sum) ∧
    Set.BijOn (fun d => min d (2 * (n / d))) (↑(oddDivisors n)) (↑(positiveColumns n)) ∧
    (positiveColumns n).card = (oddDivisors n).card ∧
    (∑ k ∈ columns n, T n k) = n * (oddDivisors n).card := by sorry

end OMA.S_oeis_a285891_c2
