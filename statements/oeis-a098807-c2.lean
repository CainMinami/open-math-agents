-- corrects: oeis-a098807
import Mathlib

/-!
# OEIS A098807

来源 https://oeis.org/A098807 ，Robert Israel 于 2026 年 3 月 16 日的评注。

本版保留奇偶性和模 3 判别，补回原版遗漏的 Dickson 猜想推论。
只有关于正的 6 的倍数的结论依赖这一猜想。
-/

namespace OMA.S_oeis_a098807_c2

/-- 三项素数等差数列的正公差。首项为素数保证自然数减法没有截断。 -/
def S : Set ℕ :=
  {k | 0 < k ∧ ∃ p : ℕ, p.Prime ∧ (p - k).Prime ∧ (p + k).Prime}

/-- Dickson 猜想。对任意有限族正斜率整系数一次式，若对每个素数都能
同时避开零剩余类，则有任意大的正整数使各式同时取正素数值。
整数的 toNat 在非正数上为零，因此不会把负素数计入。 -/
def Dickson : Prop :=
  ∀ (m : ℕ) (a b : Fin m → ℤ), (∀ i, 0 < a i) →
    (∀ q : ℕ, q.Prime → ∃ x : ℤ, ∀ i, ¬ (q : ℤ) ∣ a i * x + b i) →
    ∀ B : ℕ, ∃ n : ℕ, B < n ∧ ∀ i, (a i * (n : ℤ) + b i).toNat.Prime

/-- Israel 评注的三条结论，按原文顺序列出。 -/
theorem main :
    (∀ k ∈ S, Even k) ∧
    (Dickson → ∀ k : ℕ, 0 < k → 6 ∣ k → k ∈ S) ∧
    (∀ k : ℕ, Even k → ¬ 3 ∣ k → (k ∈ S ↔ (k + 3).Prime ∧ (2 * k + 3).Prime)) := by
  sorry

end OMA.S_oeis_a098807_c2
