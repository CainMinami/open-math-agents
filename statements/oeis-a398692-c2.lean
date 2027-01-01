-- corrects: oeis-a398692
import Mathlib

/-!
# OEIS A398692 的作者备注

来源 https://oeis.org/A398692

这是序列构造的推论，并非开放问题。下文证明的是等价关系，
不主张已经解决 Collatz 猜想。自然数按该条目的定义取正整数。
只有走到已输出项才能逆序追加整个新区块，因此无限性用已完成
阶段的输出长度无界来表述。
-/

namespace OMA.S_oeis_a398692_c2

def step (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

def reachesOne (n : ℕ) : Prop := ∃ t : ℕ, step^[t] n = 1

def Collatz : Prop := ∀ n : ℕ, 0 < n → reachesOne n

inductive Walk (old : List ℕ) : ℕ → List ℕ → Prop
  | hit {n} : n ∈ old → Walk old n []
  | fresh {n tail} : n ∉ old → Walk old (step n) tail → Walk old n (tail ++ [n])

inductive Stage : List ℕ → Prop
  | initial : Stage [1]
  | extend {old block : List ℕ} {seed : ℕ} :
      Stage old → 0 < seed → seed ∉ old →
      (∀ k, 0 < k → k < seed → k ∈ old) →
      Walk old seed block → Stage (old ++ block)

def unbounded : Prop := ∀ b : ℕ, ∃ xs, Stage xs ∧ b < xs.length

def covers : Prop := ∀ n : ℕ, 0 < n → ∃ xs, Stage xs ∧ n ∈ xs

theorem main : (unbounded ∧ covers) ↔ Collatz := by sorry

end OMA.S_oeis_a398692_c2
