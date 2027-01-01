-- corrects: oeis-a216151
import Mathlib

/-!
A216151 与 A057194 的比较。第一项结论为 Jon Perry 的原猜想。
第二项为定量加强，给出比值的双边界。下标从 1 开始。
https://oeis.org/A216151
https://oeis.org/A057194
-/
namespace OMA.S_oeis_a216151_c2

def seq (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => x
  | n + 3 => (∏ k : Fin (n + 2), seq x (k + 1)) * ∑ k : Fin (n + 2), seq x (k + 1)

def a := seq 2
def b := seq 1

theorem main : (∀ n : ℕ, 1 < n → a n > b n) ∧
    ∀ k : ℕ, 2 ^ Nat.fib (2*k+1) * b (k+3) ≤ a (k+3) ∧
      a (k+3) ≤ 2 ^ Nat.fib (2*k+3) * b (k+3) := by sorry

end OMA.S_oeis_a216151_c2
