-- corrects: oeis-a124598
import Mathlib

/-!
# OEIS A124598 与 Tomas Xordan 的平方和猜想

https://oeis.org/A124598 给出 https://oeis.org/A126769 中猜想的一个特例。
第一部分对每个大于 3 的素数要求非平凡分解。第二部分刻画其中哪些素数
具有 A124598 指定的分解，允许底数按任意顺序排列。

序列定义沿用 @Aryan-Poonacha 的形式化。猜想中正整数底数和非平凡性的
约定与 @max-otc 在 oeis-a126769 中的形式化一致。
-/

namespace OMA.S_oeis_a124598_c2

/-- A124598 的成员条件，包含原条目对余项 s 的严格上界。 -/
def isTerm (q : ℕ) : Prop :=
  q.Prime ∧ ∃ k s : ℕ, 1 < k ∧ 1 ≤ s ∧ s < (k + 1) ^ 2 ∧
    q = k ^ 2 + s ∧ (k ^ 4 + s).Prime ∧ q < k ^ 4 + s

/-- 至少两个正整数底数，且至少一个大于 1。平方和为 q，四次方和为更大的素数。 -/
def Represents (q : ℕ) (xs : List ℕ) : Prop :=
  2 ≤ xs.length ∧ (∀ k ∈ xs, 1 ≤ k) ∧ (∃ k ∈ xs, 1 < k) ∧
    (xs.map (fun k => k ^ 2)).sum = q ∧
    (xs.map (fun k => k ^ 4)).sum.Prime ∧ q < (xs.map (fun k => k ^ 4)).sum

/-- 在正整数底数中，恰有一项 k 大于 1，其余各项的数目小于 (k+1)²。 -/
def Special (xs : List ℕ) : Prop :=
  ∃ k : ℕ, xs.filter (fun x => decide (1 < x)) = [k] ∧ xs.length - 1 < (k + 1) ^ 2

theorem main :
    (∀ q : ℕ, q.Prime → 3 < q → ∃ xs : List ℕ, Represents q xs) ∧
    (∀ q : ℕ, isTerm q ↔ q.Prime ∧ ∃ xs : List ℕ, Represents q xs ∧ Special xs) := by
  sorry

end OMA.S_oeis_a124598_c2
