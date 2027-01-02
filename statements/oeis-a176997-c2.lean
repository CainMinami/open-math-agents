-- corrects: oeis-a176997
import Mathlib

/-!
# A176997 的两种定义及分解

https://oeis.org/A176997 中 Max Alekseyev (2016-09-22) 记录了原定义、
现定义和两种并集分解，第二种分解由 Alois P. Heinz 于 2010-12-10 提出。
原定义的末项底数为 A062383(n)，即严格大于 n 的最小 2 的幂。

本版保留两种分解，采用 Thomas Ordowski 在 https://oeis.org/A001567
(2016-02-20) 给出的阶乘判据独立描述合数部分，并要求证明该判据与
标准的基 2 Fermat 伪素数定义完全等价。
-/

namespace OMA.S_oeis_a176997_c2

def A176997 : Set ℕ := {n | 0 < n ∧ 2 ^ (n - 1) ≡ 1 [MOD n]}

/-- 从 2 到 2^(⌊log₂ n⌋+1) 的所有 2 的正次幂作底数，所得余数相同。 -/
def original : Set ℕ :=
  {n | Odd n ∧ ∀ j : ℕ, 1 ≤ j → j ≤ Nat.log 2 n + 1 →
    (2 ^ j) ^ (n - 1) ≡ 2 ^ (n - 1) [MOD n]}

def A065091 : Set ℕ := {n | n.Prime ∧ Odd n}

def A006005 : Set ℕ := {n | Odd n ∧ (n = 1 ∨ n.Prime)}

def A001567 : Set ℕ :=
  {n | 2 < n ∧ (n - 1).factorial + 2 ^ (n - 1) ≡ 1 [MOD n]}

theorem main :
    original = A176997 ∧
    A176997 = {1} ∪ A065091 ∪ A001567 ∧
    A176997 = A006005 ∪ A001567 ∧
    A001567 = {n : ℕ | Nat.FermatPsp n 2} := by
  sorry

end OMA.S_oeis_a176997_c2
