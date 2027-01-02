-- corrects: mo-212623
import Mathlib

/-!
# 切数入罐的强 NP 困难性

原题 https://mathoverflow.net/questions/212623
按 Thomas Kalinowski 的归约思路，以经典强 NP 完全问题 3-PARTITION
为出发点。这里给出一元编码上的具体多项式时间多对一归约。增加每个
短数的副本数以处理重复值。源问题的强 NP 完全性是采用的标准基准。

每个 cuts 元素是同一个原数的全部切块。每个 urns 元素是一只罐。
join 的等式保留重数，因而恰好使用每一块一次。p = 1 要求正整数块，
p = 0 也允许零块。对两种约定，归约的阈值都是总和除以容量。
-/

namespace OMA.S_mo_212623_c2

def UrnYes (b : Multiset ℕ) (n C T p : ℕ) : Prop :=
  ∃ cuts urns : Multiset (Multiset ℕ),
    cuts.map Multiset.sum = b ∧
    (∀ d ∈ cuts, d ≠ 0) ∧ (∀ x ∈ cuts.join, p ≤ x) ∧
    cuts.join = urns.join ∧ urns.card = n ∧
    (∀ u ∈ urns, u.card = C) ∧ (urns.map Multiset.sup).sum ≤ T

def ThreePartition (a : Multiset ℕ) (k B : ℕ) : Prop :=
  ∃ groups : Multiset (Multiset ℕ),
    groups.join = a ∧ groups.map Multiset.sum = Multiset.replicate k B ∧
    ∀ g ∈ groups, g.card = 3

def instanceData (a : Multiset ℕ) (k B : ℕ) : Multiset ℕ :=
  (2 * a.card + 1) • a + Multiset.replicate k B

/-! 一元输入为 k、B 和数列 a，各字段用 false 结束。输出为 n、C、T
及原数列。固定程序的每条指令只允许顺序复制字段或写常量符号，
最多对每个输入项或每组做一次，无嵌套循环。work 按指令、循环迭代、
块访问和写出的符号计费。-/

def ticks (n : ℕ) : List Bool := List.replicate n true

def fields (a : List ℕ) : List Bool := a.flatMap fun x => ticks x ++ [false]

inductive Times where
  | once | entries | groups

inductive Block where
  | one | stop | target | items

abbrev Program := List (Times × List Block)

def copies {α : Type} (m : ℕ) (s : List α) : List α :=
  (List.replicate m s).flatten

def iterations (a : List ℕ) (k : ℕ) : Times → ℕ
  | .once => 1
  | .entries => a.length
  | .groups => k

def emit (a : List ℕ) (B : ℕ) : Block → List Bool
  | .one => [true]
  | .stop => [false]
  | .target => ticks B
  | .items => fields a

def run (prog : Program) (a : List ℕ) (k B : ℕ) : List Bool :=
  prog.flatMap fun i => copies (iterations a k i.1) (i.2.flatMap (emit a B))

def work (prog : Program) (a : List ℕ) (k B : ℕ) : ℕ :=
  (prog.map fun i => 1 + iterations a k i.1 *
    (1 + i.2.length + (i.2.flatMap (emit a B)).length)).sum

def reduction : Program :=
  [(.entries, [.one]), (.once, [.stop]),
   (.entries, [.one, .one]), (.once, [.one, .one, .stop]),
   (.groups, [.target]), (.once, [.stop]),
   (.entries, [.items, .items]), (.once, [.items]),
   (.groups, [.target, .stop])]

theorem main :
    (∀ (b : Multiset ℕ) (n C T p : ℕ), UrnYes b n C T p → b.sum ≤ C * T) ∧
    ∀ (a : List ℕ) (k B : ℕ), 0 < k → 0 < B → a.length = 3 * k →
      a.sum = k * B → (∀ x ∈ a, B < 4 * x ∧ 2 * x < B) →
      let n := a.length
      let C := 2 * n + 2
      let b := instanceData a k B
      b.card ≤ n * C ∧ b.sum = C * (k * B) ∧
      work reduction a k B ≤ 40 * (fields (k :: B :: a)).length ^ 2 ∧
      (∃ out : List ℕ, (out : Multiset ℕ) = b ∧
        run reduction a k B = fields (n :: C :: k * B :: out)) ∧
      ∀ p : ℕ, p ≤ 1 → (ThreePartition a k B ↔ UrnYes b n C (k * B) p) := by sorry

end OMA.S_mo_212623_c2
