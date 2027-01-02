-- corrects: oeis-a107882
import Mathlib

/-!
OEIS A107882（https://oeis.org/A107882）中 Irwin 的嵌套和猜想。
将生成函数恒等式逐阶写成模 X^N 的多项式同余。
每层的 j + 1 是原式中从 1 开始的求和指标。
-/
namespace OMA.S_oeis_a107882_c2

open Polynomial

def nested : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | n + 1, u, d => ∑ j ∈ Finset.range u, nested n (j + 1 + d) (d + 1)

def generating (a : ℕ → ℕ) : Prop :=
  ∀ N : ℕ, ∃ r : ℤ[X],
    (∑ k ∈ Finset.range N, (a k : ℤ[X]) * X^k * (1 - X)^(2 + k*(k+1)/2)) +
      X^N * r = 1

theorem main : ∀ a : ℕ → ℕ, generating a ↔ ∀ n, a n = nested n 2 1 := by sorry

end OMA.S_oeis_a107882_c2
