-- corrects: oeis-a289193
import Mathlib

/-!
# OEIS A289193

来源 https://oeis.org/A289193 （Z. Seidov）。下标从 1 开始。
用三元素素数集合表示无序分拆，证明 Charles R Greathouse IV 在条目中
给出的 PARI 双循环恰好计算这一数列。外层枚举最大素数 p，内层枚举
次大素数 q，最小素数由剩余的和确定。条目没有提出渐近增长猜想。
-/

namespace OMA.S_oeis_a289193_c2

open Finset

def primePartitions (m : ℕ) : Finset (Finset ℕ) :=
  ((range (m + 1)).powersetCard 3).filter fun s =>
    (∀ p ∈ s, Nat.Prime p) ∧ ∑ p ∈ s, p = m

noncomputable def primeCube (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1) ^ 3

noncomputable def a289193 (n : ℕ) : ℕ := (primePartitions (primeCube n)).card

def pariCount (m : ℕ) : ℕ :=
  ∑ p ∈ (Icc (m / 3) (m - 4)).filter Nat.Prime,
    ((Icc ((m - p) / 2 + 1) (min (m - p) (p - 1))).filter
      fun q => Nat.Prime q ∧ Nat.Prime (m - p - q)).card

theorem main :
    (∀ n : ℕ, 1 ≤ n → a289193 n = pariCount (primeCube n)) ∧
    a289193 1 = 0 ∧ a289193 2 = 3 ∧
    primePartitions (primeCube 2) = {{19, 5, 3}, {17, 7, 3}, {13, 11, 3}} := by sorry

end OMA.S_oeis_a289193_c2
