-- corrects: mse-4499061
import Mathlib

/-!
# 奇偶完全数的共同约数和关系与分类论证

原题 https://math.stackexchange.com/questions/4499061 （Jose Arnaldo Bebita Dris）。

第一问采用原帖评论中的 gcd 关系，写成交叉相乘的等式，并用这个 gcd 判定
两个因子的大小。它适用于奇偶两类完全数，也给出了完全性的逆判据。

末问检验讨论中从中间情形移用不等式的步骤。奇数情形分解的是 n² - Q，
偶数情形分解的却是 Q - w²。下文用加法保留差的方向，用 max - min 表示绝对差。
最后一项明确否定这个推理步骤。它不对奇完全数的存在性作断言。
-/

namespace OMA.S_mse_4499061_c2

open ArithmeticFunction

/-- Q 为奇素数幂，y 为互素的另一个因子。 -/
def IndexLaw (Q y : ℕ) : Prop :=
  let g := Nat.gcd y (sigma 1 y)
  sigma 1 y = Q * g ∧ sigma 1 Q * g = 2 * y ∧
    (g = 1 ↔ y < Q) ∧ (1 < g ↔ Q < y)

/-- 欧几里得形式中除 6 外的偶完全数参数。 -/
def EvenExponent (p : ℕ) : Prop :=
  p.Prime ∧ p ≠ 2 ∧ (2 ^ p - 1).Prime

theorem main :
    (∀ q k y : ℕ, q.Prime → Odd q → Odd k → 0 < y → q.Coprime y →
      (Nat.Perfect (q ^ k * y) ↔ IndexLaw (q ^ k) y)) ∧
    (∀ q k n : ℕ, q.Prime → q % 4 = 1 → k % 4 = 1 → Odd n → q.Coprime n →
      Nat.Perfect (q ^ k * n ^ 2) →
      IndexLaw (q ^ k) (n ^ 2) ∧
      ∀ r t : ℕ, t.Coprime 2 → n ^ 2 = q ^ k + 2 ^ r * t →
        1 < Nat.gcd (n ^ 2) (sigma 1 (n ^ 2)) ∧
        (q ^ k < n * (max (2 ^ r) t - min (2 ^ r) t) ↔
          min (2 ^ r) t < n ∧ n < max (2 ^ r) t)) ∧
    (∀ p : ℕ, EvenExponent p →
      let Q := 2 ^ p - 1
      let w := 2 ^ ((p - 1) / 2)
      let a := w + 1
      let b := w - 1
      w ^ 2 = 2 ^ (p - 1) ∧ Even (Q * w ^ 2) ∧ Nat.Perfect (Q * w ^ 2) ∧
      IndexLaw Q (w ^ 2) ∧ Nat.gcd (w ^ 2) (sigma 1 (w ^ 2)) = 1 ∧
      Q = w ^ 2 + a * b ∧ a.Coprime b ∧ b < w ∧ w < a ∧
      a - b = 2 ∧ w * (a - b) < Q) ∧
    ¬ (∀ p : ℕ, EvenExponent p →
      let Q := 2 ^ p - 1
      let w := 2 ^ ((p - 1) / 2)
      let a := w + 1
      let b := w - 1
      Nat.Perfect (Q * w ^ 2) → b < w → w < a → Q < w * (a - b)) := by
  sorry

end OMA.S_mse_4499061_c2
