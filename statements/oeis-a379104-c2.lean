-- corrects: oeis-a379104
import Mathlib

/-!
# Fibonacci 与 Lucas 前缀的初等对称函数的最小递推阶

Clark Kimberling 的猜想见 https://oeis.org/A379104 。
按原条目所列的各阶递推，阶数由对称次数 k 决定，n 表示前缀长度。
互异正 Fibonacci 数从 1, 2 开始，Lucas 数按 A000032 从 2, 1 开始。
两个序列共用一个首一整系数递推，且对每个序列分别断言其最小性。
-/

namespace OMA.S_oeis_a379104_c2

open Polynomial

def a : ℕ → ℤ
  | 0 => 1
  | 1 => 2
  | n + 2 => a n + a (n + 1)

def b : ℕ → ℤ
  | 0 => 2
  | 1 => 1
  | n + 2 => b n + b (n + 1)

noncomputable def elementary (u : ℕ → ℤ) (k n : ℕ) : ℤ :=
  (∏ i ∈ Finset.range n, (1 + C (u i) * X : Polynomial ℤ)).coeff k

def IsRecurrence (p : Polynomial ℤ) (u : ℕ → ℤ) (k : ℕ) : Prop :=
  ∀ n : ℕ, ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * elementary u k (n + i) = 0

/-- 即使允许实系数和任意起始下标，每个非零递推多项式的次数也至少为 d。 -/
def OrderAtLeast (u : ℕ → ℤ) (k d : ℕ) : Prop :=
  ∀ q : ℝ[X], q ≠ 0 → ∀ N : ℕ,
    (∀ n ≥ N, ∑ i ∈ Finset.range (q.natDegree + 1),
      q.coeff i * (elementary u k (n + i) : ℝ) = 0) → d ≤ q.natDegree

theorem main : ∀ k : ℕ, 1 ≤ k →
    ∃ p : Polynomial ℤ,
      p.Monic ∧ p.natDegree = (k + 1) * (k + 2) / 2 ∧ p.coeff 0 ≠ 0 ∧
      IsRecurrence p a k ∧ IsRecurrence p b k ∧
      OrderAtLeast a k p.natDegree ∧ OrderAtLeast b k p.natDegree := by
  sorry

end OMA.S_oeis_a379104_c2
