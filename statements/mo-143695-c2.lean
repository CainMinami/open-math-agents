-- corrects: mo-143695
import Mathlib

/-!
MathOverflow 143695 (https://mathoverflow.net/questions/143695).

对每个正候选除数 d，把 n 写成 m * p^a，其中 p 是任一选定的素因子，
p 不整除 m。允许 a = 0，以便从 m 开始检验。只需查前 d 个指数。
如果其中有解，全部解从首解 r 开始构成等差数列，公差由下方的乘法阶给出。
阶为零时只有 r 一个解。此判据也涵盖 p 整除 d 和亏数为负的情形。

另给出 n 与亏数的公共素因子的精确限制，以及所有合数上可能出现的
正除数。每个奇除数甚至都能在任意大的、与之互素且含至少两个不同
素因子的奇合数上实现。原帖中的奇完全数是动机，题目本身针对一般合数。
-/

namespace OMA.S_mo_143695_c2

def deficiency (n : ℕ) : ℤ :=
  2 * (n : ℤ) ^ 2 - (ArithmeticFunction.sigma 1 (n ^ 2) : ℤ)

noncomputable def stride (m p d : ℕ) : ℕ :=
  let s := ArithmeticFunction.sigma 1 (m ^ 2)
  orderOf ((p : ZMod ((d / Nat.gcd d s) * (p - 1))) ^ 2)

theorem main :
    (∀ m p d : ℕ, 0 < m → p.Prime → m.Coprime p → 0 < d →
      (∀ a : ℕ, ¬ (d : ℤ) ∣ deficiency (m * p ^ a)) ∨
      ∃ r : ℕ, r < d ∧ ∀ a : ℕ, (d : ℤ) ∣ deficiency (m * p ^ a) ↔
        ∃ k : ℕ, a = r + stride m p d * k) ∧
    (∀ n : ℕ, 1 < n → ¬ n.Prime → ∀ p ∈ n.primeFactors,
      (p : ℤ) ∣ deficiency n ↔
        ∃ q ∈ n.primeFactors,
          (if (q : ZMod p) = 1 then p else orderOf (q : ZMod p)) ∣
            2 * n.factorization q + 1) ∧
    (∀ d : ℕ, 0 < d →
      ((∃ n : ℕ, 1 < n ∧ ¬ n.Prime ∧ (d : ℤ) ∣ deficiency n) ↔ Odd d) ∧
      (Odd d → ∀ B : ℕ, ∃ n : ℕ,
        B < n ∧ Odd n ∧ 1 < n ∧ ¬ n.Prime ∧ 2 ≤ n.primeFactors.card ∧
        n.Coprime d ∧ (d : ℤ) ∣ deficiency n)) := by sorry

end OMA.S_mo_143695_c2
