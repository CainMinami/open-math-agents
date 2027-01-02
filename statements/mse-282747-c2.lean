-- corrects: mse-282747
import Mathlib

namespace OMA.S_mse_282747_c2

/-! https://math.stackexchange.com/questions/282747
以 a 0 表示第一项。F a n 是前 n 项之积。把 n+1 拆成两个正数时，
两个较短前缀积的乘积给出一个因子。将这些因子与前 n 项之积取最小公倍数，
再除以前 n 项之积，就得到下一项的最小允许值。参数 b 的各项可独立任选正整数。
-/

def F (a : ℕ → ℕ) (n : ℕ) := ∏ i ∈ Finset.range n, a i

def Positive (a : ℕ → ℕ) := ∀ i, 0 < a i

def IntegralBinomials (a : ℕ → ℕ) :=
  ∀ m n, F a m * F a n ∣ F a (m + n)

def bound (a : ℕ → ℕ) (n : ℕ) :=
  Nat.lcm (F a n) ((Finset.range n).lcm fun i => F a (i + 1) * F a (n - i))

def Generates (b a : ℕ → ℕ) :=
  ∀ n, a n = (bound a n / F a n) * b n

def StrongDivisibility (a : ℕ → ℕ) :=
  ∀ m n : ℕ, 0 < m → 0 < n →
    Nat.gcd (a (m-1)) (a (n-1)) = a (Nat.gcd m n - 1)

/-- 斜率 r/d 在 [2/3, 1) 时，取整差分给出只取 1 和 t 的周期序列。 -/
def staircase (t r d i : ℕ) := t ^ (((i+1)*r)/d - (i*r)/d)

theorem main :
    (∀ a, Positive a → (IntegralBinomials a ↔ ∃! b, Positive b ∧ Generates b a)) ∧
    (∀ b, Positive b → ∃! a, Positive a ∧ Generates b a) ∧
    (∀ t r d : ℕ, 2 ≤ t → r < d → 2*d ≤ 3*r →
      Positive (staircase t r d) ∧ IntegralBinomials (staircase t r d) ∧
      ¬ StrongDivisibility (staircase t r d)) := by sorry

end OMA.S_mse_282747_c2
