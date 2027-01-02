-- corrects: oeis-a122957
import Mathlib

/-!
# A122957 与 A066362 的非零值

https://oeis.org/A122957 与 https://oeis.org/A066362

原猜想比较 A122957 去掉 1、2、3、4 后的集合与 A066362 的非零值域。
评审指出 22 已使逆向包含失败。这里保留两个序列的原定义和全部正整数下标，
求出两个方向的差集，并确定多出的值是否有界。

还可从 A066362 直接读出一个精确的双向刻画。取每段连续非零项的末项值，
恰好得到 A122957 去掉前四项后的集合。这个刻画是由差集问题导出的修正，
不推断原作者未写明的意图。
-/

namespace OMA.S_oeis_a122957_c2

/-- A122957 允许后面的欧拉函数值与当前值相等。 -/
def InA122957 (m : ℕ) : Prop :=
  1 ≤ m ∧ ∀ k : ℕ, m < k → Nat.totient m ≤ Nat.totient k

open Classical in
/-- A066362 给出欧拉函数首次严格下降到低于当前值的后续下标。不存在时取零。 -/
noncomputable def A066362 (n : ℕ) : ℕ :=
  if h : ∃ k : ℕ, n < k ∧ Nat.totient k < Nat.totient n then Nat.find h else 0

/-- A066362 在所有正整数下标上的非零值域。 -/
def NonzeroValue (m : ℕ) : Prop :=
  m ≠ 0 ∧ ∃ n : ℕ, 1 ≤ n ∧ A066362 n = m

/-- 两个差集、逆向包含的无界反例，以及由连续非零段末项给出的精确等式。 -/
theorem main :
    (∀ m : ℕ, (InA122957 m ∧ ¬ NonzeroValue m) ↔ 1 ≤ m ∧ m ≤ 4) ∧
    (∀ m : ℕ, (NonzeroValue m ∧ ¬ InA122957 m) ↔
      1 < m ∧ Nat.totient m < Nat.totient (m - 1) ∧
        ∃ k : ℕ, m < k ∧ Nat.totient k < Nat.totient m) ∧
    (∀ B : ℕ, ∃ m > B, NonzeroValue m ∧ ¬ InA122957 m) ∧
    (∀ m : ℕ, (InA122957 m ∧ 4 < m) ↔
      (m ≠ 0 ∧ ∃ n : ℕ, 1 ≤ n ∧ A066362 n = m ∧ A066362 (n + 1) = 0)) := by
  sorry

end OMA.S_oeis_a122957_c2
