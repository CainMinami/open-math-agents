-- corrects: oeis-a172507
import Mathlib

/-!
https://oeis.org/A172507 与 https://oeis.org/A078267 均从 1 开始。
对任意既约分数 a/b，用交叉相乘表示有限小数 n.n，保留 n 的末尾零。
A078267 要求使 k · 0.n 为整数的最小正整数 k。
第一部分判定按既约分母理解的猜想。第二部分对印刷前缀的一切延拓
判定同一猜想，不假定省略号之后的规律。
-/
namespace OMA.S_oeis_a172507_c2

def scale (n : ℕ) : ℕ := 10 ^ (Nat.digits 10 n).length

def reduced (n a b : ℕ) : Prop :=
  0 < b ∧ Nat.Coprime a b ∧ a * scale n = b * (n * scale n + n)

def clears (n : ℕ) : Set ℕ :=
  {k | 0 < k ∧ ∃ m : ℕ, k * n = m * scale n}

def printed (s : ℕ → ℕ) : Prop :=
  (List.range 8).map (fun i => s (i + 1)) =
    [10, 25, 1000, 5000, 20000, 15625, 10000000, 50000000]

theorem main :
    (∀ n a b : ℕ, 1 ≤ n → reduced n a b → IsLeast (clears n) b) ∧
    (∀ s, printed s → ∃ n : ℕ, 1 ≤ n ∧
      (∃ a b, reduced n a b ∧ IsLeast (clears n) b ∧ s n ≠ b)) := by sorry

end OMA.S_oeis_a172507_c2
