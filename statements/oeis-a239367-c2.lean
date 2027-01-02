-- corrects: oeis-a239367
import Mathlib

/-!
https://oeis.org/A239367 and https://oeis.org/A238315
按 A238315 的说明，指数从 n-1 平移到 n-1+k，初值固定。
刻画所有保持不变的位置，并对每个偏移证明 Colin Barker 的三条公式。
下标从 1 开始，生成函数常数项取零，分母常数项为 1。
-/
namespace OMA.S_oeis_a239367_c2
open PowerSeries

def b (k : ℕ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => ((n : ℤ) + 2)^2 + 2^(n + 1 + k) - 2 * b k (n + 1)

def a (k n : ℕ) : ℤ := b k (2*n - 1)

theorem main :
    (∀ i : ℕ, 1 ≤ i → ((∀ k, b k i = b 0 i) ↔ Odd i)) ∧
    ∀ k : ℕ,
    (∀ n : ℕ, 1 ≤ n → 27 * a k n = -1 + 4^n - 12*n + 36*(n : ℤ)^2) ∧
    (∀ n : ℕ, 6 ≤ n → a k n = 6*a k (n-1) - 8*a k (n-2) - 2*a k (n-3) +
      9*a k (n-4) - 4*a k (n-5)) ∧
    mk (a k) * ((X-1)^3 * (4*X-1)) =
      (-X * (7*X^2 + 2*X - 1) : PowerSeries ℤ) := by sorry

end OMA.S_oeis_a239367_c2
