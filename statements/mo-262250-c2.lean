-- corrects: mo-262250
import Mathlib

/-!
原题 https://mathoverflow.net/questions/262250 （jaredwilder）

将两个近似符号理解为同阶，分别允许任意固定的正实数上下界系数。
固定长度、指数和这些系数后，要求对所有充分大的 n 一致成立。
沿用原版的正整数 ell，并排除恒为零的关系向量。
自然数取模已保证余数非负。这里考察原题的存在性结论。
-/

namespace OMA.S_mo_262250_c2

theorem main :
    ∀ (k : ℕ) (η : ℝ) (ell : ℕ) (A B C D : ℝ),
      0 < k → 0 < η → η < 1 → 1 ≤ ell →
      0 < A → A ≤ B → 0 < C → C ≤ D →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n →
        ∀ (a : Fin k → ℕ) (p : ℕ),
          (∀ i, A * n ≤ (a i : ℝ) ∧ (a i : ℝ) ≤ B * n) →
          (∀ d : Fin k → ℤ,
            (∑ i, (a i : ℤ) * d i) = 0 →
            (∀ i, ((|d i| : ℤ) : ℝ) ≤ (n : ℝ) ^ η) →
            ∀ i, d i = 0) →
          Nat.Prime p →
          C * (n : ℝ) ^ ((ell : ℝ) + η) ≤ (p : ℝ) →
          (p : ℝ) ≤ D * (n : ℝ) ^ ((ell : ℝ) + η) →
          ∃ m : ℕ,
            (n : ℝ) ^ (η + (ell : ℝ) - 1) < (m : ℝ) ∧
            (m : ℝ) < (p : ℝ) - (n : ℝ) ^ (η + (ell : ℝ) - 1) ∧
            ∀ i, m * a i % p ≤ n ^ ell := by sorry

end OMA.S_mo_262250_c2
