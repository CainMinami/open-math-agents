-- corrects: oeis-a107886
import Mathlib

/-!
https://oeis.org/A107886
生成函数恒等式按 x 的各次幂截断表述。每层求和的实际指标为 j + 1。
-/
namespace OMA.S_oeis_a107886_c2

open Polynomial

def nested : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | n + 1, u, d =>
    ∑ j ∈ Finset.range u, nested n (j + 1 + d) (d + 1)

def HasGF (a : ℕ → ℤ) : Prop :=
  ∀ n : ℕ, (X : ℤ[X]) ^ (n + 1) ∣
    (∑ k ∈ Finset.range (n + 1),
      C (a k) * X ^ k * (1 - X) ^ (3 + k * (k + 1) / 2)) - 1

theorem main : ∀ a : ℕ → ℤ, HasGF a ↔ ∀ n, a n = (nested n 3 1 : ℤ) := by
  sorry

end OMA.S_oeis_a107886_c2
