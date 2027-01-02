-- corrects: oeis-a203470
import Mathlib

namespace OMA.S_oeis_a203470_c2

/-- A000178，包含值为 1 的 0!。 -/
def superfactorial (m : ℕ) : ℕ :=
  ∏ k ∈ Finset.range (m + 1), k.factorial

/-- A203470 的数对按较大数 k + 2 分组，较小数为 i + 2。 -/
def a203470 (n : ℕ) : ℕ :=
  ∏ k ∈ Finset.range n, ∏ i ∈ Finset.range k, (k + 4 + i)

/-- A203471 中 Greubel 乘积公式的二项式写法。 -/
def quotient (n : ℕ) : ℕ :=
  ∏ k ∈ Finset.range n, Nat.choose (2 * k + 3) k

/-- 相邻项的乘数为 A102693(n + 2)。A203470 注释的同下标整除
在 n = 2 失败。给出实际的超阶乘因子和同下标整除的充要条件。 -/
theorem main :
    (∀ n : ℕ, 1 ≤ n →
      a203470 (n + 1) = a203470 n * (n + 4).ascFactorial n ∧
      a203470 n ∣ a203470 (n + 1)) ∧
    (∀ n : ℕ, 1 ≤ n →
      a203470 n = superfactorial (n - 1) * quotient n ∧
      superfactorial (n - 1) ∣ a203470 n ∧
      (superfactorial n ∣ a203470 n ↔ n.factorial ∣ quotient n)) ∧
    ¬ (superfactorial 2 ∣ a203470 2) := by sorry

end OMA.S_oeis_a203470_c2
